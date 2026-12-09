import unittest

from mpmath import mp

from scripts.pendulum_series import PendulumSeries, evaluate

DOMAINS = ("forward", "bilateral")


class PendulumSeriesTests(unittest.TestCase):
    def setUp(self):
        precision = mp.workdps(65)
        precision.__enter__()
        self.addCleanup(precision.__exit__, None, None, None)
        self.roundoff = mp.mpf("1e-55")

    def assert_close(self, actual, expected, tolerance=None):
        if tolerance is None:
            tolerance = self.roundoff
        self.assertLessEqual(abs(actual - expected), tolerance)

    def test_physical_time_coefficients_and_origin(self):
        a, b = mp.mpf("2.25"), 9
        t0, theta0, v0 = mp.mpf("-1.75"), mp.mpf("1.2"), mp.mpf("-0.7")
        acceleration = -a * v0 - b * mp.sin(theta0)
        jerk = -a * acceleration - b * v0 * mp.cos(theta0)
        expected = (theta0, v0, acceleration / 2, jerk / 6)

        for domain in DOMAINS:
            with self.subTest(domain=domain):
                series = PendulumSeries(a=a, b=b, t0=t0, theta0=theta0, v0=v0, domain=domain)
                coefficients = series.coefficients(3)

                def angle(t):
                    return evaluate(coefficients, series.disk_coordinate(t)).theta

                self.assertEqual(series.time_at(0), t0)
                self.assertEqual(series.disk_coordinate(t0), 0)
                for actual, target in zip(mp.taylor(angle, t0, 3, direction=1), expected, strict=True):
                    self.assert_close(actual, target)

    def test_time_map_round_trip_and_near_origin(self):
        t0 = mp.mpf("0.125")
        coordinates = ("-0.99", "-0.32", "-1e-40", "0", "1e-40", "0.32", "0.99")
        for domain in DOMAINS:
            series = PendulumSeries(a="0.4", b="2.7", t0=t0, theta0="0.6", v0="1.1", domain=domain)
            for z in map(mp.mpf, coordinates):
                with self.subTest(domain=domain, z=z):
                    self.assert_close(series.disk_coordinate(series.time_at(z)), z)

    def test_forward_time_domain(self):
        series = PendulumSeries(a=0, b=1, t0=2, theta0=0, v0=2)
        # The normalized separatrix has P = 2 and delta = 1/32.
        left_endpoint = 2 - mp.mpf(1) / 32
        z = series.disk_coordinate(left_endpoint + mp.mpf(1) / 1024)
        self.assertGreater(z, -1)
        self.assertLess(z, 0)
        with self.assertRaises(ValueError):
            series.disk_coordinate(left_endpoint)
        with self.assertRaises(ValueError):
            series.disk_coordinate(left_endpoint - mp.mpf(1) / 1024)
        with self.assertRaises(ValueError):
            series.time_at(-1)

    def test_trigonometric_state_and_lift(self):
        theta0 = mp.mpf("-0.9")
        angle_shift = 6 * mp.pi
        degree = 85
        coordinate_magnitude = mp.mpf("0.32")

        for domain in DOMAINS:
            with self.subTest(domain=domain):
                base = PendulumSeries(a="0.7", b=2, theta0=theta0, v0="1.1", domain=domain)
                shifted = PendulumSeries(a="0.7", b=2, theta0=theta0 + angle_shift, v0="1.1", domain=domain)
                coefficients = base.coefficients(degree)
                shifted_coefficients = shifted.coefficients(degree)
                z = coordinate_magnitude if domain == "forward" else -coordinate_magnitude
                self.assert_close(shifted.time_at(z), base.time_at(z))
                self.assert_close(shifted_coefficients[0].theta, coefficients[0].theta + angle_shift)
                for actual, expected in zip(shifted_coefficients[1:], coefficients[1:], strict=True):
                    for value, target in zip(actual, expected, strict=True):
                        self.assert_close(value, target)
                for n in range(degree + 1):
                    circle_coefficient = mp.fsum(
                        coefficient.sine * coefficients[n - j].sine + coefficient.cosine * coefficients[n - j].cosine
                        for j, coefficient in enumerate(coefficients[: n + 1])
                    )
                    self.assert_close(circle_coefficient, int(n == 0))
                state = evaluate(coefficients, z)
                self.assert_close(state.sine, mp.sin(state.theta), mp.mpf("1e-43"))
                self.assert_close(state.cosine, mp.cos(state.theta), mp.mpf("1e-43"))

    def test_certified_angle_bound_against_exact_separatrix(self):
        radius = mp.mpf("0.61")
        for domain, z in (("forward", radius), ("forward", -radius), ("bilateral", -radius)):
            with self.subTest(domain=domain):
                series = PendulumSeries(a=0, b=1, theta0=0, v0=2, domain=domain)
                tolerance = mp.mpf("1e-18")
                degree = series.degree_for_angle_error(z, tolerance)
                bound = series.angle_tail_bound(z, degree)
                self.assertLessEqual(bound, tolerance)
                self.assertGreater(series.angle_tail_bound(z, degree - 1), tolerance)
                x = series.time_at(z)
                exact = 4 * mp.atan(mp.exp(x)) - mp.pi
                self.assert_close(evaluate(series.coefficients(degree), z).theta, exact, bound)
                self.assertEqual(series.angle_tail_bound(0, 0), 0)
                self.assertEqual(series.degree_for_angle_error(0, tolerance), 0)
                self.assertEqual(evaluate(series.coefficients(0), 0).theta, 0)
                near_boundary = mp.mpf(1) - mp.mpf("1e-45")
                self.assertGreater(series.degree_for_angle_error(near_boundary, tolerance), 10**45)

    def test_input_errors(self):
        with self.assertRaises(ValueError):
            PendulumSeries(a=-1, b=1, theta0=0, v0=0)
        with self.assertRaises(ValueError):
            PendulumSeries(a=1, b=0, theta0=0, v0=0)
        with self.assertRaises(ValueError):
            PendulumSeries(a=1, b=1, theta0=mp.inf, v0=0)
        series = PendulumSeries(a=1, b=1, theta0=0, v0=0)
        with self.assertRaises(ValueError):
            series.disk_coordinate(-1)
        with self.assertRaises(ValueError):
            series.time_at(1)
        with self.assertRaises(ValueError):
            series.coefficients(-1)
        with self.assertRaises(ValueError):
            series.degree_for_angle_error(0, 0)
        with self.assertRaises(ArithmeticError):
            series.disk_coordinate(100)


if __name__ == "__main__":
    unittest.main()
