"""Check a shared-state intervention and its independent integer replay."""

import json
import unittest
from copy import deepcopy
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from io import BytesIO
from pathlib import Path

import numpy as np

from solvers.coupled_bounds import outward
from solvers.coupled_grid import GAS, SOLID, WATER
from solvers.reaction_cert import enclose
from solvers.reaction_grid import CHANNELS, SCALE, assemble
from solvers.reaction_pair import assess, replay
from solvers.receiver import solve


def archive(data):
    stream = BytesIO()
    np.savez_compressed(stream, **data)
    stream.seek(0)
    return stream


class PairTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        case = Path(__file__).resolve().parents[1] / "examples/coupled/case.json"
        cls.p = json.loads(case.read_text(encoding="utf-8"))["parameters"] | {
            "grid": 8,
            "steps": 8,
            "iterations": 100,
            "shock_mach": 1.08,
            "swirl": 0.08,
        }
        cls.data = {}
        solve(cls.p, periods=3, gain=8, certify=False, witness=cls.data)
        cls.a = assemble(cls.p)
        cls.b = assemble(cls.p | {"modulus": 0})
        cls.g = cls.a.grid
        cls.d = cls.a.damping(cls.data["thermal"])
        cls.x, cls.v, cls.w, cls.w0 = (cls.data[k] for k in ("x", "v", "w", "w0"))
        cls.report = assess(cls.a, cls.b, cls.x, cls.v, cls.d, cls.w, cls.w0)
        cls.radii = [
            enclose(
                s.B,
                s.mass2,
                s.k16,
                s.cubic,
                cls.d,
                s.dscale,
                s.area,
                s.wind,
                cls.g.n,
                cls.g.tick,
                SCALE,
                cls.x,
                cls.v,
                u,
            )["radius"]
            for s, u in ((cls.a, cls.w), (cls.b, cls.w0))
        ]

    def test_integer_replay_and_irreversible_channels(self):
        checked = replay(self.p, 8, archive(self.data))
        self.assertEqual(json.loads(json.dumps(checked, allow_nan=False)), self.report)
        self.assertEqual(checked["radius_upper"], [outward(r) for r in self.radii])
        self.assertEqual(set(checked["heat_rate"]), set(CHANNELS))
        for k in CHANNELS:
            self.assertGreater(checked["heat_rate"][k], 0.0, k)
        port = checked["faces"]["port"]
        self.assertTrue(port["compressive"])
        self.assertEqual(port["pressure_jump"], port["midpoint"])
        self.assertGreater(port["shock_flux"], 0.0)

    def test_oriented_port_flux_per_area(self):
        port = self.report["faces"]["port"]
        i = port["index"]
        j = i - self.g.mass2.size + self.g.B.shape[0]

        def flux(r):
            speed = Decimal(r.numerator) / Decimal(r.denominator)
            mach = (3 * speed + (9 * speed**2 + 16).sqrt()) / 4
            return speed**2 * mach * (mach**2 - 1) / (2 * (mach**2 + 2))

        with localcontext() as ctx:
            ctx.prec = 120
            ends = []
            for u, err in zip((self.w, self.w0), self.radii, strict=True):
                z = int((self.a.B @ u)[j])
                self.assertEqual(z, -int(u[i]))
                relative = Q(int(self.a.wind[j]) - z, SCALE)
                ends.append((flux(relative - err), flux(relative + err)))
            (a, b), (c, d) = ends
            self.assertEqual(port["shock_flux"], outward(Q(max(a - d, c - b)), False))

    def test_faces_and_lower_rounding(self):
        g = self.g
        for key, face in self.report["faces"].items():
            i = face["index"]
            if key == "port":
                self.assertGreaterEqual(i, g.mass2.size)
            elif key == "surface":
                self.assertIn(i, g.surface)
            else:
                phase = {"gas": GAS, "water": WATER, "solid": SOLID}[key]
                self.assertEqual(g.material.flat[g.left[i]], phase)
                self.assertEqual(g.material.flat[g.right[i]], phase)
            gap = Q(abs(int(self.w[i]) - int(self.w0[i])), SCALE) - sum(self.radii)
            for field, exact in (
                ("midpoint", gap),
                ("velocity", 2 * gap),
                ("displacement", gap / g.tick),
                ("acceleration", 2 * g.tick * gap),
            ):
                self.assertGreater(face[field], 0.0)
                self.assertLessEqual(Q(face[field]), exact)
                self.assertLessEqual(Q(str(face[field])), exact)
                self.assertEqual(face[field], outward(exact, False))

    def test_gas_curl_and_rotation(self):
        g = self.g
        row = self.report["gas_curl"]
        k = row["axis"]
        i, j = (k + 1) % 3, (k + 2) % 3
        velocities = self.a.centered(2 * (self.w - self.w0) / SCALE).reshape(
            (3, *g.material.shape)
        )

        def derivative(axis, comp):
            return np.gradient(velocities[comp], axis=2 - axis) * g.n

        curl = derivative(i, j) - derivative(j, i)
        q = Q(abs(float(curl.flat[row["cell"]]))) - 4 * g.n * sum(self.radii)
        self.assertEqual(row["lower"], outward(q, False))
        self.assertGreater(row["lower"], 0.0)
        rot = self.report["rotation"]
        self.assertTrue(rot["gas"])
        self.assertLess(max(rot["elastic"][1], rot["zero_mu"][1]), 0.0)
        self.assertGreater(rot["lower"], 0.0)

    def test_bad_iterate_gives_no_positive_conclusion(self):
        q = assess(self.a, self.b, self.x, self.v, self.d, self.w, self.w)
        self.assertTrue(all(f["velocity"] == 0 for f in q["faces"].values()))
        self.assertEqual(max(q["heat_rate"].values()), 0.0)
        self.assertEqual(q["rotation"]["lower"], 0.0)
        self.assertEqual(q["gas_curl"]["lower"], 0.0)
        self.assertEqual(q["faces"]["port"]["shock_flux"], 0.0)
        u = self.w.copy()
        v = self.w0.copy()
        u[-1], v[-1] = np.iinfo(np.int64).max, np.iinfo(np.int64).min
        bad = assess(self.a, self.b, self.x, self.v, self.d, u, v)
        port = bad["faces"]["port"]
        self.assertFalse(port["compressive"])
        self.assertEqual(port["pressure_jump"], 0.0)
        self.assertEqual(port["shock_flux"], 0.0)

    def test_reject_other_changes(self):
        with self.assertRaises(ValueError):
            assess(self.a, self.a, self.x, self.v, self.d, self.w, self.w0)
        for key in (
            "mass2",
            "damping0",
            "wind",
            "area",
            "k16",
            "B",
            "share",
            "material",
        ):
            with self.subTest(key=key):
                b = deepcopy(self.b)
                if key in ("B", "share"):
                    getattr(b, key).data[0] += 1
                elif key == "material":
                    b.grid.material.flat[0] = SOLID
                else:
                    getattr(b, key)[0] += 1
                with self.assertRaises(ValueError):
                    assess(self.a, b, self.x, self.v, self.d, self.w, self.w0)

    def test_reject_unusable_records(self):
        for bad in (
            {"other": np.zeros(2)},
            {"x": self.x.astype(object)},
            {"thermal": self.data["thermal"].astype(np.float32)},
            {"w0": self.w0[:-1]},
        ):
            with self.subTest(key=next(iter(bad))), self.assertRaises(ValueError):
                replay(self.p, 8, archive(self.data | bad))
