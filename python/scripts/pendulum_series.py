"""Conformal power series for the unforced pendulum with viscous damping."""

from __future__ import annotations

from dataclasses import dataclass
from itertools import accumulate
from typing import TYPE_CHECKING, Literal, NamedTuple, TypeAlias

from mpmath import mp, mpf

if TYPE_CHECKING:
    from collections.abc import Sequence

RealInput: TypeAlias = int | float | str | mpf
TimeDomain: TypeAlias = Literal["forward", "bilateral"]


class State(NamedTuple):
    """Angle, dimensionless angular velocity, sine, and cosine."""

    theta: mpf
    p: mpf
    sine: mpf
    cosine: mpf


def _state_coefficients(initial_state: State, gamma: mpf, slopes: Sequence[mpf]) -> list[State]:
    """Expand the normalized state given the coefficients of the inverse time derivative."""
    series = [initial_state]
    field_coefficients: list[State] = []
    for n in range(len(slopes)):
        p = series[n].p
        p_slope = -gamma * p - series[n].sine
        sine_slope = mp.fsum(series[j].p * series[n - j].cosine for j in range(n + 1))
        cosine_slope = -mp.fsum(series[j].p * series[n - j].sine for j in range(n + 1))
        field_coefficients.append(State(p, p_slope, sine_slope, cosine_slope))
        series.append(
            State(
                *(
                    mp.fsum(slopes[j] * field_coefficients[n - j][component] for j in range(n + 1)) / (n + 1)
                    for component in range(len(initial_state))
                )
            )
        )
    return series


def _finite_real(value: RealInput, name: str) -> mpf:
    number = mp.mpf(value)
    if not mp.isfinite(number):
        raise ValueError(f"{name} must be finite")
    return number


def _time_disk_radius(gamma: mpf, speed_bound: mpf) -> mpf:
    return 1 / (2 * (gamma + 2) * (speed_bound + 2))


def _inverse_square_root(polynomial: Sequence[mpf], count: int) -> list[mpf]:
    """Return coefficients of the inverse square root with positive constant term."""
    coefficients = [1 / mp.sqrt(polynomial[0])]
    for n in range(1, count):
        last = min(n, len(polynomial) - 1)
        # B g^2 = 1 gives 2 B g' + B' g = 0.
        convolution = mp.fsum((2 * n - j) * polynomial[j] * coefficients[n - j] for j in range(1, last + 1))
        coefficients.append(-convolution / (2 * n * polynomial[0]))
    return coefficients


@dataclass(frozen=True)
class _ForwardMap:
    half_width: mpf
    wave_number: mpf
    w0: mpf
    speed_bound: mpf

    def coordinate(self, x: mpf) -> mpf:
        if x <= -self.half_width:
            raise ValueError("The forward chart requires normalized time x > -delta")
        # The hyperbolic addition formula avoids cancellation at x = 0.
        q = mp.tanh(self.wave_number * x / 2)
        c = self.w0 / mp.sqrt(1 + self.w0**2)
        return q * (1 + q * c) / (q + c)

    def inverse(self, z: mpf) -> mpf:
        w = self.w0 * (1 + z) / (1 - z)
        # Rationalize sinh(asinh(w) - asinh(w0)) to retain accuracy near z = 0.
        sinh_difference = 4 * self.w0**2 * z / (1 - z) ** 2
        sinh_difference /= w * mp.sqrt(1 + self.w0**2) + self.w0 * mp.sqrt(1 + w**2)
        return mp.asinh(sinh_difference) / self.wave_number

    def slope_coefficients(self, count: int) -> list[mpf]:
        w0_squared = self.w0**2
        # h' = (2 w0 / k) / [(1 - z) sqrt((1 - z)^2 + w0^2 (1 + z)^2)].
        radicand = (1 + w0_squared, 2 * (w0_squared - 1), 1 + w0_squared)
        inverse_root = _inverse_square_root(radicand, count)
        return [2 * self.w0 * partial_sum / self.wave_number for partial_sum in accumulate(inverse_root)]

    def angle_bound(self, radius_ratio: mpf) -> mpf:
        return 1 + self.speed_bound * mp.log1p(2 * self.w0 * radius_ratio) / self.wave_number


@dataclass(frozen=True)
class _BilateralMap:
    kappa: mpf
    clock_scale: mpf
    initial_speed: mpf

    def coordinate(self, x: mpf) -> mpf:
        return mp.tanh(mp.sinh(self.kappa * x) / self.clock_scale)

    def inverse(self, z: mpf) -> mpf:
        return mp.asinh(self.clock_scale * mp.atanh(z)) / self.kappa

    def slope_coefficients(self, count: int) -> list[mpf]:
        scale_squared = self.clock_scale**2
        radicand = [mp.mpf(0)] * count
        radicand[0] = mp.mpf(1)
        # For even n > 0, [z^n] atanh(z)^2 is (2/n) times the sum of 1/j over odd j < n.
        odd_harmonic_sum = mp.mpf(0)
        for n in range(2, count, 2):
            odd_harmonic_sum += 1 / mp.mpf(n - 1)
            radicand[n] = (2 * scale_squared / n) * odd_harmonic_sum
        inverse_root = _inverse_square_root(radicand, count)
        # The remaining denominator in h' is 1 - z^2.
        scale = self.clock_scale / self.kappa
        slopes: list[mpf] = []
        for n, coefficient in enumerate(inverse_root):
            slopes.append(scale * coefficient + (slopes[n - 2] if n >= 2 else 0))
        return slopes

    def angle_bound(self, radius_ratio: mpf) -> mpf:
        max_real_clock = self.clock_scale * mp.log(radius_ratio) / 2
        return 1 + 2 * (2 + abs(self.initial_speed)) * max_real_clock / self.kappa


class PendulumSeries:
    r"""Build the series for physical inputs using the active mpmath precision.

    Parameters
    ----------
    a, b : RealInput
        Linear damping and restoring coefficients, with a >= 0 and b > 0.
    theta0, v0 : RealInput
        Unwrapped initial angle and angular velocity at t0.
    t0 : RealInput, optional
        Initial physical time.
    domain : {"forward", "bilateral"}, optional
        The forward chart covers $t > t_0 - \delta/\sqrt{b}$ with the half-width
        $\delta$ defined in the manuscript. The bilateral chart covers all real times.
    """

    def __init__(
        self,
        *,
        a: RealInput,
        b: RealInput,
        theta0: RealInput,
        v0: RealInput,
        t0: RealInput = 0,
        domain: TimeDomain = "forward",
    ) -> None:
        damping = _finite_real(a, "a")
        restoring = _finite_real(b, "b")
        if damping < 0 or restoring <= 0:
            raise ValueError("The coefficients must satisfy a >= 0 and b > 0")
        self._time_scale = mp.sqrt(restoring)
        self._time_origin = _finite_real(t0, "t0")
        self._gamma = damping / self._time_scale
        initial_angle = _finite_real(theta0, "theta0")
        initial_speed = _finite_real(v0, "v0") / self._time_scale
        self._initial_state = State(initial_angle, initial_speed, mp.sin(initial_angle), mp.cos(initial_angle))
        self._map: _ForwardMap | _BilateralMap
        if domain == "forward":
            speed_bound = mp.sqrt(initial_speed**2 + 4 * mp.sin(initial_angle / 2) ** 2)
            half_width = _time_disk_radius(self._gamma, speed_bound) / 2
            self._map = _ForwardMap(
                half_width=half_width,
                wave_number=mp.pi / (2 * half_width),
                w0=mp.sinh(mp.pi / 2),
                speed_bound=speed_bound,
            )
        elif domain == "bilateral":
            kappa = self._gamma + 1
            half_width = kappa * _time_disk_radius(self._gamma, abs(initial_speed)) / 4
            self._map = _BilateralMap(kappa, 4 * half_width / mp.pi, initial_speed)
        else:
            raise ValueError(f"Unknown time domain {domain!r}")

    def _real_coordinate(self, z: RealInput) -> mpf:
        coordinate = _finite_real(z, "z")
        if abs(coordinate) >= 1:
            raise ValueError("z must lie inside the real interval of the time map")
        return coordinate

    def disk_coordinate(self, t: RealInput) -> mpf:
        """Map a physical time to its real disk coordinate."""
        x = self._time_scale * (_finite_real(t, "t") - self._time_origin)
        z = self._map.coordinate(x)
        if abs(z) >= 1:
            raise ArithmeticError("The disk coordinate rounded to the boundary. Increase mpmath precision.")
        return z

    def time_at(self, z: RealInput) -> mpf:
        """Return the physical time at a real disk coordinate."""
        return self._time_origin + self._map.inverse(self._real_coordinate(z)) / self._time_scale

    def coefficients(self, degree: int) -> list[State]:
        """Return the Taylor coefficients up to and including degree."""
        if degree < 0:
            raise ValueError("degree must be nonnegative")
        if degree == 0:
            return [self._initial_state]
        slopes = self._map.slope_coefficients(degree)
        return _state_coefficients(self._initial_state, self._gamma, slopes)

    def _log_tail_parameters(self, radius: mpf) -> tuple[mpf, mpf]:
        # rho = (1 + r) / 2 and q = r / rho. Compute the gaps without subtracting q or rho from 1.
        gap = 1 - radius
        radius_ratio = (3 + radius) / gap
        log_prefactor = mp.log(self._map.angle_bound(radius_ratio)) - mp.log(gap / (1 + radius))
        log_decay = mp.log1p(gap / (2 * radius))
        return log_prefactor, log_decay

    def angle_tail_bound(self, z: RealInput, degree: int) -> mpf:
        """Evaluate the analytic truncation bound for the angle at a real coordinate."""
        if degree < 0:
            raise ValueError("degree must be nonnegative")
        radius = abs(self._real_coordinate(z))
        if radius == 0:
            return mp.mpf(0)
        log_prefactor, log_decay = self._log_tail_parameters(radius)
        return mp.exp(log_prefactor - (degree + 1) * log_decay)

    def degree_for_angle_error(self, z: RealInput, tolerance: RealInput) -> int:
        """Return the degree selected by the analytic truncation bound."""
        radius = abs(self._real_coordinate(z))
        error_target = _finite_real(tolerance, "tolerance")
        if error_target <= 0:
            raise ValueError("tolerance must be positive")
        if radius == 0:
            return 0
        log_prefactor, log_decay = self._log_tail_parameters(radius)
        return max(0, int(mp.ceil((log_prefactor - mp.log(error_target)) / log_decay)) - 1)


def evaluate(coefficients: Sequence[State], z: RealInput) -> State:
    """Evaluate a truncated state polynomial at a real coordinate."""
    if not coefficients:
        raise ValueError("At least one state coefficient is required")
    coordinate = _finite_real(z, "z")
    theta = p = sine = cosine = mp.mpf(0)
    for coefficient in reversed(coefficients):
        theta = theta * coordinate + coefficient.theta
        p = p * coordinate + coefficient.p
        sine = sine * coordinate + coefficient.sine
        cosine = cosine * coordinate + coefficient.cosine
    return State(theta, p, sine, cosine)
