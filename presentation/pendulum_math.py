"""Exact numerical ODE solvers and conformal map helpers for visual animations."""
from __future__ import annotations

from typing import Callable

import numpy as np
from scipy.integrate import solve_ivp


def solve_pendulum_trajectory(
    theta0: float,
    p0: float,
    gamma: float,
    t_max: float,
    num_points: int = 800,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Integrate theta'' + gamma * theta' + sin(theta) = 0 cleanly with SciPy."""
    t_eval = np.linspace(0.0, t_max, num_points)

    def rhs(_t: float, y: np.ndarray) -> list[float]:
        return [y[1], -gamma * y[1] - np.sin(y[0])]

    sol = solve_ivp(rhs, (0.0, t_max), [theta0, p0], t_eval=t_eval, rtol=1e-10, atol=1e-12)
    return sol.t, sol.y[0], sol.y[1]


def make_pendulum_interpolator(
    theta0: float,
    p0: float,
    gamma: float,
    t_max: float,
) -> tuple[Callable[[float], float], Callable[[float], float]]:
    """Return pure-Python interpolators (theta(t), p(t)) safe for Manim hashing."""
    t, th, p = solve_pendulum_trajectory(theta0, p0, gamma, t_max, num_points=1200)
    t_tuple = tuple(float(v) for v in t)
    th_tuple = tuple(float(v) for v in th)
    p_tuple = tuple(float(v) for v in p)

    def eval_th(val: float) -> float:
        return float(np.interp(val, t_tuple, th_tuple))

    def eval_p(val: float) -> float:
        return float(np.interp(val, t_tuple, p_tuple))

    return eval_th, eval_p


def conformal_tanh_strip(z: complex | np.ndarray) -> complex | np.ndarray:
    """Warm-up map w(z) = tanh((pi / 2) * z) sending |Im z| < 1/2 to the unit disk."""
    return np.tanh((np.pi / 2.0) * z)


def bilateral_inverse_xi(tau: complex | np.ndarray, kappa: float) -> complex | np.ndarray:
    """Inverse stretch g(tau) = (1/kappa) * arcsinh(tau) mapping strip to narrowing funnel."""
    return np.arcsinh(tau) / kappa


def bilateral_disk_w(tau: complex | np.ndarray, scale_l: float) -> complex | np.ndarray:
    """Second stage w = tanh(tau / L) sending |Im tau| < eta = pi*L/4 onto unit disk."""
    return np.tanh(tau / scale_l)
