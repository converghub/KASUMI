"""Independent time replay, feedback comparison and uncertainty checks."""

import copy
import hashlib
import io
import json
import unittest
from fractions import Fraction as F

from solvers import mixed
from solvers.ribbon import tail_mass
from tests.check_mixed import verify


def experiment(**options):
    output = io.BytesIO()
    data = mixed.run(**options, trace=output)
    return data, output.getvalue()


class MixedMotion(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data, cls.trace = experiment()
        cls.small, cls.short = experiment(steps=32)

    def test_replay(self):
        verify(self.data, self.trace)
        mass = tail_mass()
        self.assertEqual(self.data["active"]["coeff"][5], [mass.lo, mass.hi])
        self.assertTrue(
            all(self.data[key]["closingLower"] > 0 for key in ("active", "control"))
        )
        for m, t, n in (
            (F(1001, 1000), 128, 32),
            (F(3, 2), 48, 128),
            (5, 160, 64),
            (100, 8192, 96),
        ):
            with self.subTest(mach=m):
                verify(*experiment(steps=n, mach=m, duration=F(1, t)))

    def test_separation_before_and_after_refinement(self):
        a, b = self.data["active"], self.data["control"]
        for x, y in (
            (a["coarseFinal"], b["coarseFinal"]),
            (a["frames"][-1], b["frames"][-1]),
        ):
            for key in mixed.KEYS[6:11]:
                self.assertGreater(x[key][0], 0)
                self.assertLess(1000 * x[key][1], 987 * y[key][0])
        f, g = a["frames"][-1], b["frames"][-1]
        self.assertGreater(f["reading"][0], g["reading"][1])
        self.assertLess(f["pressure"][1], g["pressure"][0])
        self.assertGreater(f["h"][0], 0)
        self.assertEqual([0, 0], g["c"])
        self.assertGreater(1 - F(f["shock"][1], g["shock"][0]), F("0.040497"))
        self.assertLess(1 - F(f["shock"][0], g["shock"][1]), F("0.040499"))

    def test_refinement_and_rendering(self):
        verify(self.small, self.short)
        more = mixed.run(steps=32, modes=12)
        f, g, h = [a["active"]["frames"][-1] for a in (self.data, self.small, more)]
        for key in mixed.KEYS:
            self.assertLessEqual(max(f[key][0], g[key][0]), min(f[key][1], g[key][1]))
            self.assertEqual(h[key], g[key])
        for name, bound in (
            ("positionRadius", "9.70e-11"),
            ("velocityRadius", "5.71e-9"),
            ("gradientRadius", "1.51e-9"),
            ("rateGradientRadius", "8.79e-8"),
        ):
            self.assertLess(F(f[name], mixed.ONE), F(bound))
            self.assertLess(f[name], g[name])
            self.assertLessEqual(h[name], g[name])
        self.assertLess(h["gradientRadius"], g["gradientRadius"])
        self.assertEqual(self.small["active"]["digest"], more["active"]["digest"])

    def test_table_coarser_resolutions(self):
        medium, raw = experiment(steps=128)
        verify(medium, raw)
        for study, upper in (
            (self.small, ("3.93e-7", "2.35e-5", "6.05e-6", "3.58e-4")),
            (medium, ("6.20e-9", "3.66e-7", "9.53e-8", "5.57e-6")),
        ):
            frame = study["active"]["frames"][-1]
            keys = (
                "positionRadius",
                "velocityRadius",
                "gradientRadius",
                "rateGradientRadius",
            )
            for name, bound in zip(keys, upper, strict=True):
                self.assertLess(F(frame[name], mixed.ONE), F(bound))

    def test_rehashed_bad_steps(self):
        for label, offset in (("active", 0), ("control", 32)):
            for index in (1, 2, 3):
                with self.subTest(label=label, index=index):
                    rows = self.short.splitlines(keepends=True)
                    row = json.loads(rows[offset])
                    row[index][4] = [0, 0]
                    rows[offset] = (json.dumps(row) + "\n").encode()
                    bad = copy.deepcopy(self.small)
                    bad[label]["digest"] = hashlib.sha256(
                        b"".join(rows[offset : offset + 32])
                    ).hexdigest()
                    with self.assertRaises(ValueError):
                        verify(bad, b"".join(rows))

    def test_metadata_and_bounds(self):
        for field in (
            "pressure",
            "reading",
            "mechanical",
            "balance",
            "positionRadius",
            "velocityRadius",
            "gradientRadius",
            "rateGradientRadius",
        ):
            data = copy.deepcopy(self.small)
            data["active"]["frames"][-1][field] = (
                0 if field.endswith("Radius") else [0, 0]
            )
            with self.subTest(field=field), self.assertRaises(ValueError):
                verify(data, self.short)
        for key, value in (
            ("modes", 0),
            ("modes", True),
            ("time", "0"),
            ("steps", 16),
            ("mach", "1"),
        ):
            with self.subTest(key=key), self.assertRaises(ValueError):
                verify(dict(self.small, **{key: value}), self.short)
        bad = copy.deepcopy(self.small)
        bad["active"]["closingLower"] = mixed.ONE
        with self.assertRaises(ValueError):
            verify(bad, self.short)

    def test_invalid_and_unresolved(self):
        for kw in (
            {"mach": 1},
            {"mach": 1.5},
            {"steps": 17},
            {"modes": True},
            {"duration": 0},
        ):
            with self.subTest(kw=kw), self.assertRaises(ValueError):
                mixed.run(**kw)
        with self.assertRaises(ArithmeticError):
            mixed.run(steps=16, mach=100, duration=F(1, 8))
