"""Checks for transverse strip enclosures and their infinite mass."""

import unittest
from decimal import Decimal, localcontext
from fractions import Fraction as Q

from solvers.ribbon import ribbon_error, ribbon_value, tail_mass
from solvers.sweep_box import ONE


def transition(u):
    """Independent high-precision sample of g(u)/(g(u)+g(1-u))."""
    a = (-1 / u).exp()
    return a / (a + (-1 / (1 - u)).exp())


class Ribbon(unittest.TestCase):
    def assert_encloses(self, box, value):
        self.assertLessEqual(box.lo, value * ONE)
        self.assertGreaterEqual(box.hi, value * ONE)

    def test_disjoint_and_sharp(self):
        for n in range(14):
            center = Q(1, 2 << n)
            amplitude = Q(1, 1 << (n * (n + 2)))
            self.assertEqual(ribbon_value(center, n).hi, 0)
            for box in (ribbon_error(n), ribbon_value(center, n + 1)):
                self.assert_encloses(box, amplitude)
                self.assertLessEqual(box.hi - box.lo, 1)
            for sign in (-1, 1):
                self.assertEqual(ribbon_value(center * (1 + Q(sign, 4)), 14).hi, 0)
                self.assert_encloses(
                    ribbon_value(center * (1 + Q(sign, 8)), 14), amplitude
                )
                self.assert_encloses(
                    ribbon_value(center * (1 + Q(3 * sign, 16)), 14), amplitude / 2
                )
        for coordinate in (-1, 0, Q(1, 3), Q(2, 3)):
            self.assertEqual(ribbon_value(coordinate, 14).hi, 0)

    def test_transition_against_independent_exponential(self):
        with localcontext() as ctx:
            ctx.prec = 80
            for k in (1, 4, 32, 125, 127, 128, 129, 192, 252, 255):
                u = Q(k, 256)
                value = transition(Decimal(k) / 256)
                for sign in (-1, 1):
                    t = (1 + sign * (2 - u) / 8) / 2
                    box = ribbon_value(t, 1)
                    self.assert_encloses(box, value)
                    self.assertLess(box.hi - box.lo, 4096)

    def test_mass_by_monotone_sums(self):
        # Integrate S² directly by left and right sums. Include the
        # omitted widths using the cruder bound 0 ≤ S² ≤ 1 everywhere.
        with localcontext() as ctx:
            ctx.prec = 70
            n = 1024
            left = sum(transition(Decimal(i) / n) ** 2 for i in range(1, n)) / n
            right = left + Decimal(1) / n
            t = [Decimal(2) ** (-2 * i * (i + 2) - i - 3) for i in range(7)]
            lower = 6 * (1 + left) * sum(t[:-1])
            upper = 6 * (1 + right) * sum(t[:-1]) + 24 * t[-1]
            mass = tail_mass()
            self.assertGreater(mass.lo, lower * ONE)
            self.assertLess(mass.hi, upper * ONE)
            self.assertLess((mass.hi - mass.lo) * 5_000_000_000, ONE)

    def test_refinement(self):
        fine = tail_mass()
        for panels, modes in ((64, 6), (256, 6), (4096, 0), (4096, 2)):
            wider = tail_mass(panels, modes)
            self.assertLess(wider.lo, fine.lo)
            self.assertGreater(wider.hi, fine.hi)
        self.assertLess(
            tail_mass(4096, 7).hi - tail_mass(4096, 7).lo, fine.hi - fine.lo
        )

    def test_invalid_parameters(self):
        for bad in (-1, 1.5, True):
            with self.assertRaises(ValueError):
                ribbon_error(bad)
            with self.assertRaises(ValueError):
                ribbon_value(Q(1, 3), bad)
            with self.assertRaises(ValueError):
                tail_mass(modes=bad)
            with self.assertRaises(ValueError):
                tail_mass(panels=bad)
        with self.assertRaises(ValueError):
            tail_mass(0)
        with self.assertRaises(TypeError):
            ribbon_value(0.4, 3)
