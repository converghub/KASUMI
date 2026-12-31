"""Grid input, interpolation and proof source for WP 43."""
from fractions import Fraction as Q
from io import StringIO
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import random
import subprocess
import sys
import unittest

if __package__:
    from . import evolve
else:
    import evolve

EXAMPLE = Path(__file__).resolve().parents[1] / "records" / "evolve"
SAMPLE = (EXAMPLE / "grid.csv").read_text(encoding="utf-8")


class GridChecks(unittest.TestCase):
    def test_sharp_example(self):
        axes, data = evolve.grid(StringIO(SAMPLE))
        self.assertEqual(len(data), 16)
        for (t, x, y, z), a in data.items():
            d = Q(1, 1024)
            self.assertEqual(a, Q(3, 2) + d if t else Q(1, 2) + (4*x+2*y+z)*d/7)
        result = evolve.report(axes, data, [Q(1), Q(0), Q(0), Q(0)])
        self.assertEqual(result["uniformEnergyBound"], Q(3073, 1048576))
        self.assertEqual(result["amplitudeBound"], Q(1, 1024))
        gas, liquid, solid = result["energies"]
        self.assertEqual(gas - Q(13, 4), result["uniformEnergyBound"])
        self.assertEqual(Q(7, 4) - liquid, result["uniformEnergyBound"])
        self.assertEqual(solid, 1)
        self.assertEqual(evolve.lean_case(axes, data),
                         (EXAMPLE / "case.lean").read_text(encoding="utf-8"))

    def test_nonuniform_tensor(self):
        rows = [",".join(evolve.HEADER)]
        coordinates = [[0, Q(2, 3), 1], [-1, Q(-1, 3), 1], [-1, 1], [-1, 1]]

        def affine(t, x, y, z):
            return t + Q(1, 2) + Q(1, 64)*(x - 2*y + 3*z + t*x*y*z)

        for pos in reversed(list(product(*coordinates))):
            rows.append(",".join(map(str, (*pos, affine(*pos)))))
        axes, data = evolve.grid(rows)
        self.assertEqual(evolve.report(axes, data)["cells"], 4)
        for pos in product([Q(0), Q(1, 4), Q(2, 3), Q(1)],
                           [Q(-1), Q(-1, 3), Q(1, 2), Q(1)], [Q(-1, 2)], [Q(1, 3)]):
            at = evolve.interpolate(axes, data, pos)
            self.assertEqual(at["amplitude"], affine(*pos))
            self.assertEqual(sum(at["energies"]), 6)

    def test_translated_and_sheared_grid(self):
        axes, data = evolve.grid(StringIO(SAMPLE))
        shear = Q(2), Q(-3)
        result = evolve.report(axes, data, [Q(1), Q(-3), Q(0), Q(0)], shear)
        self.assertEqual(result["materialPoint"], (1, 0, 0, 0))
        self.assertEqual(result["energies"][0] - Q(29, 4), result["uniformEnergyBound"])
        self.assertEqual(Q(23, 4) - result["energies"][1], result["uniformEnergyBound"])
        self.assertEqual(result["energies"][2], 5)
        self.assertEqual(result["exchange"][0] - 3, result["uniformExchangeBound"])
        self.assertEqual(result["exchange"][1], -result["exchange"][0])
        self.assertEqual(result["exchange"][2], 0)
        # A wall point can lie outside the original spatial cube.
        at = evolve.interpolate(axes, data, [Q(1), Q(-4), Q(-1), Q(0)], shear)
        self.assertEqual(at["materialPoint"], (1, 1, -1, 0))
        self.assertEqual(at["energies"], [5, 8, 5])
        self.assertEqual(at["exchange"], [0, 0, 0])
        with self.assertRaises(ValueError):
            evolve.interpolate(axes, data, [Q(1), Q(0), Q(0), Q(0)], shear)

    def test_signed_amplitudes(self):
        axes, data = evolve.grid(StringIO(SAMPLE))
        neg = {p: -v for p, v in data.items()}
        point = [Q(1), Q(0), Q(0), Q(0)]
        a = evolve.interpolate(axes, data, point)
        b = evolve.interpolate(axes, neg, point)
        self.assertEqual(a["energies"], b["energies"])
        self.assertEqual(a["exchange"], b["exchange"])
        self.assertEqual(b["exchange"][0], Q(1537, 512))

    def test_uniform_bounds_at_rational_queries(self):
        rng = random.Random(43)
        axes = [[Q(0), Q(2, 5), Q(1)], [Q(-1), Q(1, 8), Q(1)],
                [Q(-1), Q(-1, 3), Q(1)], [Q(-1), Q(2, 9), Q(1)]]
        for scale in (1, 64, 1024, 65537):
            data = {p: p[0] + Q(1, 2) + Q(rng.randint(-10, 10), scale)
                    for p in product(*axes)}
            for _ in range(500):
                t, x, y, z = (Q(rng.randint(a, 30), 30) for a in (0, -30, -30, -30))
                a, u = Q(rng.randint(-50, 50), 7), Q(rng.randint(-240, 240), 5)
                point = (t, x + (u + a*y)*t, y, z)
                r = evolve.report(axes, data, point, (a, u))
                self.assertEqual(r["materialPoint"], (t, x, y, z))
                beta = (1-x*x)*(1-y*y)*(1-z*z)
                inc = beta*(t + Q(1, 2))**2
                power = 2*beta*(t + Q(1, 2))
                self.assertEqual(sum(r["energies"]), 6 + 3*a*a*t)
                self.assertEqual(sum(r["exchange"]), 0)
                for e, expected in zip(r["energies"], (1+inc, 4-inc, 1), strict=True):
                    self.assertLessEqual(abs(e - expected - a*a*t), r["uniformEnergyBound"])
                for p, expected in zip(r["exchange"], (power, -power, 0), strict=True):
                    self.assertLessEqual(abs(p - expected), r["uniformExchangeBound"])

    def test_32_cell_cover(self):
        axes = [[Q(i, 4) for i in range(5)]] + [[Q(-1), Q(0), Q(1)]]*3
        data = {p: p[0] + Q(1, 2) for p in product(*axes)}
        self.assertEqual(len(data), 135)
        self.assertEqual(evolve.report(axes, data)["cells"], 32)
        src = evolve.lean_case(axes, data)
        for j in range(32):
            self.assertIn(f"change tile{j}.contains x", src)
        self.assertEqual(src.count("theorem certified"), 32)
        # Direct interval witnesses avoid a timeout from 128 arithmetic searches.
        self.assertNotIn("linarith", src)
        self.assertNotIn(" / 1)", src)
        self.assertIn("theorem guarantee_moving", src)

    def test_no_extrapolation(self):
        axes, data = evolve.grid(StringIO(SAMPLE))
        with self.assertRaises(ValueError):
            evolve.interpolate(axes, data, (Q(0), Q(0), Q(0), Q(1001, 1000)))

    def test_reject_incomplete_ambiguous_or_malformed(self):
        rows = SAMPLE.splitlines()
        for case in (rows[:-1], rows+[rows[-1]], rows[1:], [rows[0]],
                     [s.replace("511/1024", "1/0") for s in rows],
                     [s.replace("511/1024", "NaN") for s in rows],
                     [s.replace("0,-1,", "-1,-1,") for s in rows],
                     rows[:-1]+["1,1,1,1"]):
            with self.subTest(case=case), self.assertRaises(ValueError):
                evolve.grid(case)

    def test_exact_input_and_zero_defect(self):
        rows = [",".join(evolve.HEADER)]
        for t, x, y, z in product([0, 1], [-1, 1], [-1, 1], [-1, 1]):
            rows.append(f"{t},{x},{y},{z},{t}.5")
        axes, data = evolve.grid(rows)
        self.assertEqual(evolve.report(axes, data)["uniformEnergyBound"], 0)
        self.assertEqual(evolve.number("0.1"), Q(1, 10))

    def test_cli_preserves_input(self):
        with TemporaryDirectory() as folder:
            target = Path(folder) / "source.csv"
            target.write_text(SAMPLE, encoding="utf-8")
            run = subprocess.run([sys.executable, "-B", evolve.__file__, target, "--lean", target],
                                 capture_output=True, text=True)
            self.assertNotEqual(run.returncode, 0)
            self.assertEqual(target.read_text(encoding="utf-8"), SAMPLE)


if __name__ == "__main__":
    unittest.main()
