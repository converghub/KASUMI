"""Independent physical-unit checks of the one-step reaction enclosure."""

import unittest
from decimal import Decimal, localcontext
from fractions import Fraction as Q

import numpy as np
from scipy import sparse

from solvers.reaction_cert import enclose, supply_cap


def sample():
    return {
        "B": sparse.csr_matrix(
            [[1, -1, 0], [0, 1, -1], [-1, 0, 1], [1, 0, 0], [0, 0, -1]]
        ),
        "mass2": [2, 3, 5],
        "k16": [2, 4, 6, 8, 5],
        "cubic": [True, False, True, True, False],
        "damping": [9, 2, 4, 1, 0],
        "dscale": 7,
        "area": [3, 3, 0, 3, 3],
        "wind": [22, -15, 0, 14, 4],
        "n": 3,
        "tick": 5,
        "scale": 10,
        "x": np.array([15, -4, -1], dtype=np.int64),
        "v": np.array([-1, 5, 3], dtype=np.int64),
        "w": np.array([4, -8, 6], dtype=np.int64),
    }


def dense_check(p, real):
    """Evaluate the constitutive law directly without the integer lattice."""
    B = p["B"].toarray().tolist()
    h = real(1) / int(p["tick"])
    scale = int(p["scale"])
    x = [real(int(a)) * h / scale for a in p["x"]]
    v = [real(int(a)) / scale for a in p["v"]]
    w = [real(int(a)) / scale for a in p["w"]]
    forces = []
    for j, row in enumerate(B):
        s = sum(a * b for a, b in zip(row, x))
        z = sum(a * b for a, b in zip(row, w))
        t = s + h * z
        k = real(int(p["k16"][j])) / 16
        q = 2 * k * int(p["n"]) ** 2 / 3 if p["cubic"][j] else 0
        d = real(int(p["damping"][j])) / int(p["dscale"])
        push = 0
        r = real(int(p["wind"][j])) / scale - z
        if r > 0 and p["area"][j]:
            if real is Q:
                # The rational fixture uses only unit positive relative speed.
                assert r == 1
                mach = Q(2)
            else:
                mach = (3 * r + (9 * r**2 + 16).sqrt()) / 4
            push = int(p["area"][j]) * r * mach
        forces.append(k * (s + t) / 2 + q * (s + t) * (s**2 + t**2) / 4 + d * z - push)
    residual = [
        int(m) * (w[i] - v[i]) + h * sum(row[i] * f for row, f in zip(B, forces))
        for i, m in enumerate(p["mass2"])
    ]
    squared = sum(a**2 for a in residual) / int(min(p["mass2"])) ** 2
    work = sum(a * b for a, b in zip(residual, w))
    return squared, work


class ReactionCertificate(unittest.TestCase):
    def check_rational(self, p):
        cert = enclose(**p)
        squared, work = dense_check(p, Q)
        for name in ("radius", "work_lo", "work_hi"):
            self.assertIsInstance(cert[name], Q)
        self.assertEqual(cert["work_lo"], work)
        self.assertEqual(cert["work_hi"], work)
        radius = cert["radius"]
        self.assertGreaterEqual(radius**2, squared)
        self.assertLess(max(0, radius - Q(1, 2**80)) ** 2, squared)

    def test_rational_pressure_and_composite_force(self):
        self.check_rational(sample())

    def test_irrational_pressure_mixed_signs(self):
        p = sample()
        p["wind"] = [17, -15, 9, 15, 4]
        p["area"] = [3] * 5
        cert = enclose(**p)
        with localcontext() as context:
            context.prec = 110

            def dec(q):
                return Decimal(q.numerator) / q.denominator

            squared, work = dense_check(p, Decimal)
            self.assertLess(dec(cert["work_lo"]), work)
            self.assertGreater(dec(cert["work_hi"]), work)
            self.assertLess(cert["work_hi"] - cert["work_lo"], Q(1, 2**80))
            error = dec(cert["radius"]) - squared.sqrt()
            self.assertGreaterEqual(error, 0)
            self.assertLess(error, Decimal("1e-23"))

    def test_exact_midpoint_with_active_shock(self):
        # At w = 1/2 the impulse is -1, cancelling the inertial term.
        p = {
            "B": sparse.csr_matrix([[1]]),
            "mass2": [2],
            "k16": [0],
            "cubic": [False],
            "damping": [0],
            "dscale": 1,
            "area": [1],
            "wind": [15],
            "n": 1,
            "tick": 2,
            "scale": 10,
            "x": np.array([0]),
            "v": np.array([0]),
            "w": np.array([5]),
        }
        self.assertEqual(
            enclose(**p), {"radius": Q(0), "work_lo": Q(0), "work_hi": Q(0)}
        )
        p["w"][0] = -4
        cert = enclose(**p)
        self.assertGreaterEqual(cert["radius"], Q(9, 10))
        self.assertGreater(cert["work_lo"], 0)

    def test_two_faces_with_elastic_and_shock_reaction(self):
        # At w* = (-1/2, 1/2), elastic, inlet and viscous row forces are
        # (-7/2, -4, 1/2). Their pullback (1/2, 4) cancels 2m(w* - v).
        p = {
            "B": sparse.csr_matrix([[1, -1], [-1, 0], [0, 1]]),
            "mass2": [2, 4],
            "k16": [48, 0, 0],
            "cubic": [True, False, False],
            "damping": [0, 0, 1],
            "dscale": 1,
            "area": [0, 2, 0],
            "wind": [0, 24, 0],
            "n": 2,
            "tick": 1,
            "scale": 16,
            "x": np.array([0, 0]),
            "v": np.array([-4, 24]),
            "w": np.array([-8, 8]),
        }
        self.assertEqual(enclose(**p)["radius"], 0)
        for i in range(-12, 13):
            p["w"][:] = [-8 + i, 8 - i]
            cert = enclose(**p)
            self.assertGreaterEqual(cert["radius"] ** 2, 2 * Q(i, 16) ** 2)

    def test_five_heat_rates_at_known_solution(self):
        # At w*=1 the four dissipative forces sum to 5, the inlet
        # contributes -4, h=1/2, and 2m(w*-v)=-1/2.
        p = {
            "B": sparse.csr_matrix(np.ones((5, 1), dtype=np.int64)),
            "mass2": [2],
            "k16": [0] * 5,
            "cubic": [False] * 5,
            "damping": [1, 2, 3, 4, 0],
            "dscale": 2,
            "area": [0, 0, 0, 0, 2],
            "wind": [0, 0, 0, 0, 8],
            "kind": np.array([0, 1, 2, 3, 0], dtype=np.int8),
            "n": 2,
            "tick": 2,
            "scale": 4,
            "x": np.array([0]),
            "v": np.array([5]),
            "w": np.array([4]),
        }
        rates = [Q(1), Q(1, 2), Q(1), Q(3, 2), Q(2)]
        cert = enclose(**p)
        self.assertEqual(cert["radius"], 0)
        self.assertEqual(cert["heat_lo"], rates)
        self.assertEqual(cert["heat_hi"], rates)
        self.assertEqual(cert["production_lo"], sum(rates))
        self.assertEqual(cert["production_hi"], sum(rates))
        # Trial speeds include reversed motion and a closed inlet.
        for u in range(-8, 13):
            p["w"][0] = u
            cert = enclose(**p)
            for a, rate, b in zip(cert["heat_lo"], rates, cert["heat_hi"], strict=True):
                self.assertIsInstance(a, Q)
                self.assertIsInstance(b, Q)
                self.assertLessEqual(0, a)
                self.assertLessEqual(a, rate)
                self.assertLessEqual(rate, b)
        self.assertEqual(cert["heat_lo"], [Q(0)] * 5)
        # At the final trial speed 3 the port is closed and d*z² = 5*9.
        self.assertEqual(cert["production_lo"], 45)
        self.assertEqual(cert["production_hi"], 45)

    def test_irrational_heat_endpoints_and_row_widths(self):
        p = sample()
        p.update(
            wind=[17, -15, 9, 15, 4],
            kind=[1, 0, 3, 2, 2],
            area=[3] * 5,
            damping=[9, 2, 4, 1, 3],
            mass2=[2000, 4000, 5000],
            v=p["w"].copy(),
        )
        cert = enclose(**p)
        e = cert["radius"]
        visc_lo, visc_hi = [Q(0)] * 4, [Q(0)] * 4
        with localcontext() as context:
            context.prec = 140

            def dec(q):
                return Decimal(q.numerator) / q.denominator

            def heat(r):
                speed = max(Decimal(0), dec(r))
                m = (3 * speed + (9 * speed**2 + 16).sqrt()) / 4
                return speed**2 * m * (m**2 - 1) / (2 * (m**2 + 2))

            shock_lo, shock_hi = Decimal(0), Decimal(0)
            trial = Decimal(0)
            for j, row in enumerate(p["B"].toarray().tolist()):
                z = Q(sum(a * b for a, b in zip(row, p["w"].tolist())), p["scale"])
                width = sum(map(abs, row)) * e
                d = Q(p["damping"][j], p["dscale"])
                k = p["kind"][j]
                visc_lo[k] += d * max(abs(z) - width, 0) ** 2
                visc_hi[k] += d * (abs(z) + width) ** 2
                r = Q(p["wind"][j], p["scale"]) - z
                shock_lo += p["area"][j] * heat(r - width)
                shock_hi += p["area"][j] * heat(r + width)
                trial += dec(d * z**2) + p["area"][j] * heat(r)
            self.assertEqual(cert["heat_lo"][1:], visc_lo)
            self.assertEqual(cert["heat_hi"][1:], visc_hi)
            self.assertGreater(shock_lo, 0)
            for gap in (
                shock_lo - dec(cert["heat_lo"][0]),
                dec(cert["heat_hi"][0]) - shock_hi,
                trial - dec(cert["production_lo"]),
                dec(cert["production_hi"]) - trial,
            ):
                self.assertGreater(gap, 0)
                self.assertLess(gap, Decimal("1e-24"))

    def test_supply_cap(self):
        # u=1/2 gives M(2u)=2, hence the contribution equals the area.
        exact = supply_cap([13, 7, 0, 42], [5, -2, 99, 0], np.int64(10))
        self.assertIsInstance(exact, Q)
        self.assertEqual(exact, 13)
        self.assertEqual(supply_cap([], [], 1), 0)
        area = np.array([12, 3, 7, 0, 11, 20], dtype=np.int64)
        wind = np.array([23, 12, 5, 88, 0, -91], dtype=np.int64)
        bound = supply_cap(area, wind, 11)
        with localcontext() as context:
            context.prec = 110
            cap = Decimal(0)
            for a, speed in zip(area.tolist(), wind.tolist()):
                u = max(Decimal(0), Decimal(speed) / 11)
                r = 2 * u
                m = (3 * r + (9 * r**2 + 16).sqrt()) / 4
                cap += a * r * m * u
            gap = Decimal(bound.numerator) / bound.denominator - cap
            self.assertGreater(gap, 0)
            self.assertLess(gap, Decimal("1e-23"))
        # The 64-bit inputs have an exact result even when their cubes overflow.
        big = np.int64(1 << 60)
        self.assertEqual(supply_cap([big], [big], np.int64(1 << 61)), int(big))

    def test_supply_cap_rejects_malformed_data(self):
        for area, wind, scale in (
            ([-1], [5], 10),
            ([1], [5.0], 10),
            ([1], [], 10),
            ([1], [5], 0),
            ([1], [5], True),
            (1, [5], 1),
        ):
            with (
                self.subTest(area=area, wind=wind, scale=scale),
                self.assertRaises(ValueError),
            ):
                supply_cap(area, wind, scale)

    def test_products_and_row_sums_exceed_int64(self):
        p = sample()
        top, bottom = np.iinfo(np.int64).max, np.iinfo(np.int64).min
        p["x"][:] = [top, bottom, top]
        p["v"][:] = [bottom, top, 1]
        p["w"][:] = [top, bottom, -1]
        p["mass2"] = np.array([top, 5, 10], dtype=np.int64)
        p["k16"] = np.array([top, 2, 5, 1, 8], dtype=np.int64)
        p["damping"] = np.array([10**38, 0, 5, 0, top], dtype=object)
        p["wind"] = [top - bottom + 10, bottom - top, 0, top + 10, 11]
        p["tick"] = np.int64(3)
        p["dscale"] = np.int64(11)
        p["scale"] = np.int64(10)
        self.check_rational(p)

    def test_invalid_inputs(self):
        for key, value in (
            ("mass2", [1, 0, 3]),
            ("mass2", [1, -1, 3]),
            ("mass2", [1, True, 3]),
            ("k16", [1, 1, 1, -1, 1]),
            ("damping", [-1] * 5),
            ("area", [-1] * 5),
            ("wind", [0.5] * 5),
            ("wind", [1]),
            ("cubic", [1] * 5),
            ("kind", [0] * 4),
            ("kind", [0, 1, 2, 3, 4]),
            ("kind", [-1] * 5),
            ("kind", [False] * 5),
            ("tick", 0),
            ("n", -1),
            ("scale", False),
            ("dscale", 0),
            ("tick", 2.0),
            ("x", np.zeros(3, dtype=np.int32)),
            ("v", np.zeros(3)),
            ("w", np.zeros((3, 1), dtype=np.int64)),
            ("B", sample()["B"].tocsc()),
            ("B", sample()["B"].astype(float)),
        ):
            with self.subTest(key=key, value=value), self.assertRaises(ValueError):
                enclose(**{**sample(), key: value})
        for name, value in (
            ("indices", -1),
            ("indices", 3),
            ("data", 2),
            ("indptr", 1),
        ):
            p = sample()
            getattr(p["B"], name)[0] = value
            with self.subTest(name=name, value=value), self.assertRaises(ValueError):
                enclose(**p)


if __name__ == "__main__":
    unittest.main()
