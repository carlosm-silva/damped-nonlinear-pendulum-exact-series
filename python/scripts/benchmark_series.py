"""Reproduce the finite-time checks and truncation comparisons for EXACT_SERIES."""

from __future__ import annotations

from dataclasses import dataclass
from platform import python_version
from typing import TYPE_CHECKING, Literal, NamedTuple

from mpmath import __version__ as mpmath_version
from mpmath import mp, mpf

from scripts.pendulum_series import PendulumSeries, State, _state_coefficients, evaluate

if TYPE_CHECKING:
    from collections.abc import Callable

    from scripts.pendulum_series import RealInput, TimeDomain

WORKING_DIGITS = 75
INTEGRATOR_TOLERANCE = "1e-62"
INTEGRATOR_DEGREE = 50
ANGLE_TOLERANCE = "1e-24"
SAMPLE_RADIUS = "0.6"
BOUNDARY_DIGITS = (1, 3, 6, 12)
COMPARISON_TIMES = ("0.05", "0.1", "0.2", "0.5", "1")
COMPARISON_DEGREES = (16, 32)
BINARY64_SIGNIFICAND_BITS = 53


@dataclass(frozen=True)
class Case:
    name: str
    gamma: RealInput
    theta0: RealInput
    p0: RealInput
    reference: Literal["IVP", "Separatrix", "Jacobi libration", "Jacobi rotation"] = "IVP"
    b: RealInput = 1
    t0: RealInput = 0


UNDERDAMPED_CASE = Case("Underdamped", "0.6", "1.1", "-0.4")


class Measurement(NamedTuple):
    degree: int
    angle_error: mpf
    speed_error: mpf
    angle_tail: mpf


def _cases() -> tuple[Case, ...]:
    return (
        Case("Sink equilibrium", "0.6", 0, 0),
        Case("Saddle equilibrium", "0.6", mp.pi, 0),
        UNDERDAMPED_CASE,
        Case("Critical damping", 2, "1.8", "0.35"),
        Case("Overdamped", 4, "-2.5", "1.1"),
        Case("Near saddle", "0.7", mp.pi - mp.mpf("1e-6"), 0),
        Case("Positive rotation, damped", "0.15", 2 * mp.pi - mp.mpf("0.005"), "4.5"),
        Case("Negative rotation, damped", "0.15", -2 * mp.pi + mp.mpf("0.005"), "-4.5"),
        Case("Undamped separatrix", 0, 0, 2, "Separatrix"),
        Case("Undamped libration", 0, 0, "1.4", "Jacobi libration"),
        Case("Undamped rotation", 0, 0, 3, "Jacobi rotation"),
        Case("Translated physical time", "0.75", "1.2", -mp.mpf(7) / 30, b=9, t0="-1.75"),
    )


def _build_series(case: Case, domain: TimeDomain) -> PendulumSeries:
    time_scale = mp.sqrt(case.b)
    return PendulumSeries(
        a=mp.mpf(case.gamma) * time_scale,
        b=case.b,
        theta0=case.theta0,
        v0=mp.mpf(case.p0) * time_scale,
        t0=case.t0,
        domain=domain,
    )


def _integrated_reference(case: Case, direction: int) -> Callable[[mpf], tuple[mpf, mpf]]:
    gamma = mp.mpf(case.gamma)

    def rhs(_x: mpf, state: tuple[mpf, mpf]) -> tuple[mpf, mpf]:
        theta, p = state
        return direction * p, -direction * (gamma * p + mp.sin(theta))

    solution = mp.odefun(
        rhs,
        0,
        (mp.mpf(case.theta0), mp.mpf(case.p0)),
        tol=mp.mpf(INTEGRATOR_TOLERANCE),
        degree=INTEGRATOR_DEGREE,
    )

    def reference(x: mpf) -> tuple[mpf, mpf]:
        theta, p = solution(abs(x))
        return theta, p

    return reference


def _reference(case: Case, direction: int) -> Callable[[mpf], tuple[mpf, mpf]]:
    if case.reference == "Separatrix":
        return lambda x: (4 * mp.atan(mp.exp(x)) - mp.pi, 2 / mp.cosh(x))
    if case.reference == "Jacobi libration":
        amplitude = mp.mpf(case.p0) / 2
        parameter = amplitude**2
        return lambda x: (
            2 * mp.asin(amplitude * mp.ellipfun("sn", x, parameter)),
            2 * amplitude * mp.ellipfun("cn", x, parameter),
        )
    if case.reference == "Jacobi rotation":
        p0 = mp.mpf(case.p0)
        parameter = 4 / p0**2
        quarter_period = mp.ellipk(parameter)

        def rotation(x: mpf) -> tuple[mpf, mpf]:
            argument = p0 * x / 2
            turns = mp.floor((argument + quarter_period) / (2 * quarter_period))
            phase = argument - 2 * turns * quarter_period
            sn = mp.ellipfun("sn", phase, parameter)
            cn = mp.ellipfun("cn", phase, parameter)
            dn = mp.ellipfun("dn", phase, parameter)
            return 2 * (mp.atan2(sn, cn) + turns * mp.pi), p0 * dn

        return rotation
    return _integrated_reference(case, direction)


def _measure(series: PendulumSeries, samples: dict[mpf, tuple[mpf, mpf]], case_name: str) -> Measurement:
    coordinates = {x: series.disk_coordinate(x) for x in samples}
    tolerance = mp.mpf(ANGLE_TOLERANCE)
    degree = max(series.degree_for_angle_error(z, tolerance) for z in coordinates.values())
    coefficients = series.coefficients(degree)
    max_angle_error = mp.mpf(0)
    max_speed_error = mp.mpf(0)
    max_angle_tail = mp.mpf(0)

    for x, z in coordinates.items():
        theta_ref, p_ref = samples[x]
        state = evaluate(coefficients, z)
        max_angle_error = max(max_angle_error, abs(state.theta - theta_ref))
        max_speed_error = max(max_speed_error, abs(state.p - p_ref))
        max_angle_tail = max(max_angle_tail, series.angle_tail_bound(z, degree))

    if max(max_angle_error, max_speed_error, max_angle_tail) > tolerance:
        raise RuntimeError(f"{case_name} exceeded the benchmark tolerance")
    return Measurement(degree, max_angle_error, max_speed_error, max_angle_tail)


def _format_number(number: mpf, digits: int = 3) -> str:
    return str(mp.nstr(number, digits, min_fixed=-2, max_fixed=2))


def _comparison_table() -> None:
    print("| Case | γ | θ₀ | p₀ | x* | Degree F / B | Max angle error F / B | Reference |")
    print("| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |")
    max_speed_error = mp.mpf(0)
    max_angle_tail = mp.mpf(0)
    for case in _cases():
        forward = _build_series(case, "forward")
        bilateral = _build_series(case, "bilateral")
        time_origin = mp.mpf(case.t0)
        time_scale = mp.sqrt(case.b)
        end_time = min(forward.time_at(SAMPLE_RADIUS), bilateral.time_at(SAMPLE_RADIUS))
        x_limit = time_scale * (end_time - time_origin)
        positive_reference = _reference(case, 1)
        negative_reference = _reference(case, -1)
        positive = {time_origin + x / time_scale: positive_reference(x) for x in (x_limit / 2, x_limit)}
        negative = {time_origin + x / time_scale: negative_reference(x) for x in (-x_limit / 2, -x_limit)}
        if case.name.endswith("rotation, damped") and abs(positive[max(positive)][0]) <= 2 * mp.pi:
            raise RuntimeError(f"{case.name} did not cross the expected lift boundary")
        forward_result = _measure(forward, positive, case.name)
        bilateral_result = _measure(bilateral, positive | negative, case.name)
        max_speed_error = max(max_speed_error, forward_result.speed_error, bilateral_result.speed_error)
        max_angle_tail = max(max_angle_tail, forward_result.angle_tail, bilateral_result.angle_tail)
        print(
            f"| {case.name} | {_format_number(mp.mpf(case.gamma))} "
            f"| {_format_number(mp.mpf(case.theta0), 9)} | {_format_number(mp.mpf(case.p0))} "
            f"| {_format_number(x_limit)} | {forward_result.degree} / {bilateral_result.degree} "
            f"| {_format_number(forward_result.angle_error)} / {_format_number(bilateral_result.angle_error)} "
            f"| {case.reference} |"
        )
    print(
        f"\nMaximum speed error {_format_number(max_speed_error)}. Maximum angle tail {_format_number(max_angle_tail)}."
    )


def _boundary_table() -> None:
    forward = _build_series(UNDERDAMPED_CASE, "forward")
    bilateral = _build_series(UNDERDAMPED_CASE, "bilateral")
    print("\n| 1 − z | x forward | Terms forward | x bilateral | Terms bilateral |")
    print("| ---: | ---: | ---: | ---: | ---: |")
    for digits in BOUNDARY_DIGITS:
        z = 1 - mp.mpf(10) ** -digits
        forward_terms = forward.degree_for_angle_error(z, ANGLE_TOLERANCE) + 1
        bilateral_terms = bilateral.degree_for_angle_error(z, ANGLE_TOLERANCE) + 1
        print(
            f"| 1e-{digits} | {_format_number(forward.time_at(z))} | {forward_terms:,} "
            f"| {_format_number(bilateral.time_at(z))} | {bilateral_terms:,} |"
        )


def _degree_comparison_table() -> None:
    case = UNDERDAMPED_CASE
    forward = _build_series(case, "forward")
    bilateral = _build_series(case, "bilateral")
    degree_limit = max(COMPARISON_DEGREES)
    theta0 = mp.mpf(case.theta0)
    initial_state = State(theta0, mp.mpf(case.p0), mp.sin(theta0), mp.cos(theta0))
    raw_slopes = [mp.mpf(1)] + [mp.mpf(0)] * (degree_limit - 1)
    raw_coefficients = _state_coefficients(initial_state, mp.mpf(case.gamma), raw_slopes)
    forward_coefficients = forward.coefficients(degree_limit)
    bilateral_coefficients = bilateral.coefficients(degree_limit)
    reference = _reference(case, 1)

    print("\n| x | Degree | Raw Taylor angle error | Forward angle error | Bilateral angle error |")
    print("| ---: | ---: | ---: | ---: | ---: |")
    for x in map(mp.mpf, COMPARISON_TIMES):
        theta_ref, _ = reference(x)
        forward_z = forward.disk_coordinate(x)
        bilateral_z = bilateral.disk_coordinate(x)
        for degree in COMPARISON_DEGREES:
            raw_angle = evaluate(raw_coefficients[: degree + 1], x).theta
            forward_angle = evaluate(forward_coefficients[: degree + 1], forward_z).theta
            bilateral_angle = evaluate(bilateral_coefficients[: degree + 1], bilateral_z).theta
            print(
                f"| {_format_number(x)} | {degree} "
                f"| {_format_number(abs(raw_angle - theta_ref))} "
                f"| {_format_number(abs(forward_angle - theta_ref))} "
                f"| {_format_number(abs(bilateral_angle - theta_ref))} |"
            )

    rounding_coordinate = 1 - mp.mpf(2) ** -(BINARY64_SIGNIFICAND_BITS + 1)
    forward_time = _format_number(forward.time_at(rounding_coordinate), 6)
    bilateral_time = _format_number(bilateral.time_at(rounding_coordinate), 6)
    print(f"\nCorrectly rounded binary64 reaches z = 1 at x = {forward_time} forward and {bilateral_time} bilateral.")


def main() -> None:
    """Print Markdown with comparisons, analytic term counts, and rounding thresholds."""
    print(f"Python {python_version()}, mpmath {mpmath_version}, working precision {WORKING_DIGITS} digits.\n")
    with mp.workdps(WORKING_DIGITS):
        _comparison_table()
        _boundary_table()
        _degree_comparison_table()


if __name__ == "__main__":
    main()
