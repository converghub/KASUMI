"""Cross-check the propagated bounds with rational discrete trajectories."""

import gzip
import json
import unittest
from fractions import Fraction as Q
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest.mock import patch

import numpy as np
from scipy.sparse import csr_matrix

from solvers.coupled_fields import _gradient, curl
from solvers.coupled_grid import GAS, SOLID
from solvers.reaction_grid import CHANNELS, SCALE, Stencil, assemble
from solvers.reaction_history import Recorder
from solvers.reaction_orbit import (
    _U,
    _cell_error,
    _cubic_error,
    _curl_square,
    _fields,
    _Orbit,
    _pressure,
    _sqrt_up,
    verify,
)
from solvers.receiver import Stepper, inlet, study


def tiny(*, n=1, tick=1, mass2=2, initial=0, k=0, d=0, area=0, wind=0):
    g = SimpleNamespace(n=n, tick=tick, cells=1, Rscale=32 * tick, volume=Q(1, n**3))
    return Stencil(
        g,
        np.array([0]),
        csr_matrix([[1]], dtype=np.int64),
        csr_matrix([[4]], dtype=np.int64),
        np.array([mass2]),
        np.array([16 * k]),
        np.array([k != 0]),
        np.array([2]),
        np.array([area]),
        np.array([round(wind * SCALE)]),
        np.array([round(d * g.Rscale)]),
        5,
        np.array([round(initial * SCALE)]),
    )


def sample():
    src = Path(__file__).resolve().parents[1] / "examples/receiver/case.json"
    case = json.loads(src.read_text())
    case["parameters"].update(grid=8, steps=8)
    return case


class OrbitTests(unittest.TestCase):
    def test_lattice_endpoints(self):
        for p, q in ((0, 5), (1, 5), (3, 1), (12, 3), (13, 3), (10**90 + 1, 1)):
            v = _sqrt_up(p, q)
            self.assertGreaterEqual(v**2 * q, p)
            if v:
                self.assertLess((v - 1) ** 2 * q, p)
        self.assertEqual(_cell_error(0, 0, 2.0**-1074), 1)
        self.assertEqual(_cell_error(0, 1, 2.0**-1074), 1)
        self.assertEqual(_cell_error(_U, _U, 1.0), 0)

    def test_cubic_shift_covers_both_signs(self):
        # q = 2/3 k n². Exercise s*t < 0 and changes of the active endpoint.
        for n, tick, k16 in ((1, 2, 1), (5, 7, 13), (12, 24, 381)):
            q = Q(k16 * n**2, 24)
            for s, z in ((104, -533), (0, 0), (-507, 22), (20, -40)):
                u, v = Q(s, tick * SCALE), Q(s + z, tick * SCALE)
                e = (1 << 43) + 1
                bound = Q(_cubic_error(n, tick, k16, s, z, e), _U)
                for sign in (-1, 1):
                    shift = sign * Q(4 * e, _U * k16)
                    old = q * (u + v) * (u**2 + v**2) / 4
                    new = (
                        q
                        * (u + v + 2 * shift)
                        * ((u + shift) ** 2 + (v + shift) ** 2)
                        / 4
                    )
                    self.assertLessEqual(abs(new - old), bound)

    def test_no_restart_after_exact_second_step(self):
        # First-step error persists through a zero-residual second step.
        run = _Orbit(tiny(initial=Q(1, 4)))
        start, offset = SCALE // 4, SCALE // 1024
        run.step(np.array([start + offset]), np.zeros(1))
        report = run.step(np.array([start + 2 * offset]), np.zeros(1))
        self.assertEqual(report["endpoint_velocity_upper"], 2 / 1024)
        self.assertEqual(report["midpoint_velocity_upper"], 2 / 1024)
        self.assertEqual(report["displacement_upper"], 3 / 1024)
        self.assertEqual(report["cell_heat_error_upper"], 0)

    def test_cubic_oscillator(self):
        # m=1, k=3, q=2, h=1. Each excursion 0 ↔ ±1 has secant ±2.
        # The exact periodic midpoints are 1, -1, -1, 1.
        run = _Orbit(tiny(initial=2, k=3))
        x, v = 0, 2
        for i, w in enumerate((1, -1, -1, 1)):
            mid = w * SCALE + (i == 0)
            report = run.step(np.array([mid]), np.zeros(1))
            x += w
            v = 2 * w - v
            dv = Q(int(run.v[0]), SCALE) - v
            dx = Q(int(run.x[0]), SCALE) - x
            self.assertLessEqual(abs(dv), Q(report["endpoint_velocity_upper"]))
            self.assertLessEqual(abs(dx), Q(report["displacement_upper"]))
            self.assertLessEqual(
                dv**2 + 3 * dx**2, Q(report["mechanical_norm_upper"]) ** 2
            )
        self.assertEqual((x, v), (0, 2))

    def test_simultaneous_shock_and_cubic(self):
        # h=1/4, m=1/2, k=3, q=8, d=1/8.  For w=-1/4, r=1, M=2.
        # Secant = -193/2048, d w = -1/32, load = 2.  These data
        # make the exact discrete midpoint and both heat increments dyadic.
        w = Q(-1, 4)
        initial = w + Q(-4353, 8192)
        run = _Orbit(
            tiny(
                n=2,
                tick=4,
                mass2=1,
                initial=initial,
                k=3,
                d=Q(1, 8),
                area=1,
                wind=Q(3, 4),
            )
        )
        report = run.step(np.array([round(w * SCALE)]), np.array([65 / 512]))
        self.assertTrue(all(v == 0 for v in report.values()))
        self.assertEqual(run.heat()["shock"], [1 / 64] * 2)
        self.assertEqual(run.heat()["solid"], [1 / 4096] * 2)
        self.assertEqual(run.low, run.high)
        self.assertEqual(Q(run.low[0], _U), Q(65, 512))

    def test_crossing_compression_cutoff(self):
        # True state lies on the disconnected branch at exactly zero.
        for sign in (-1, 1):
            run = _Orbit(tiny(area=1))
            run.step(np.array([sign * SCALE // 64]), np.zeros(1))
            self.assertEqual(run.heat()["shock"][0], 0)
            if sign < 0:
                self.assertGreater(run.heat()["shock"][1], 0)
            else:
                # No compressive load: the radius equals the trial speed,
                # so the upper end of the relative speed is exactly zero.
                self.assertEqual(run.heat()["shock"][1], 0)

    def test_thermal_feedback_with_fractional_shares(self):
        # A two-face system. Solve the exact 2x2 midpoint equations
        # independently over Q, without using Stepper or the checker.
        h = Q(1, 4)
        B = [(1, -1), (0, 1), (1, 0), (0, -1)]
        shares = [(1, 3), (2, 2), (0, 4), (4, 0)]
        k16, base = [16, 8, 0, 4], [16, 8, 32, 4]
        mass2 = [2, 3]
        g = SimpleNamespace(n=2, tick=4, cells=2, Rscale=128, volume=Q(1, 8))
        x, v, temp = [Q(0)] * 2, [Q(1, 4), Q(-1, 8)], [Q(0)] * 2
        run = _Orbit(
            Stencil(
                g,
                np.array([]),
                csr_matrix(B),
                csr_matrix(np.array(shares).T),
                np.array(mass2),
                np.array(k16),
                np.zeros(4, dtype=bool),
                np.arange(4),
                np.zeros(4, dtype=np.int64),
                np.zeros(4, dtype=np.int64),
                np.array(base),
                5,
                np.array([round(a * SCALE) for a in v]),
            )
        )
        total = [Q(0)] * 4
        for step in range(4):
            mat = [[Q(2), Q(0)], [Q(0), Q(3)]]
            rhs = [2 * v[0], 3 * v[1]]
            hot = []
            for j, row in enumerate(B):
                local = sum(Q(shares[j][c], 4) * temp[c] for c in range(2))
                d, k = Q(base[j], 128) * (1 + 5 * local), Q(k16[j], 16)
                hot.append(d)
                strain = row[0] * x[0] + row[1] * x[1]
                for i in range(2):
                    rhs[i] -= h * row[i] * k * strain
                    for t in range(2):
                        mat[i][t] += h * row[i] * row[t] * (d + h * k / 2)
            (a, b), (c, d) = mat
            det = a * d - b * c
            w = [(d * rhs[0] - b * rhs[1]) / det, (a * rhs[1] - c * rhs[0]) / det]
            v = [2 * w[i] - v[i] for i in range(2)]
            x = [x[i] + h * w[i] for i in range(2)]
            for j, (left, right) in enumerate(B):
                increment = h * hot[j] * (left * w[0] + right * w[1]) ** 2
                total[j] += increment * g.volume
                for i in range(2):
                    temp[i] += increment * Q(shares[j][i], 4)

            # Add both fixed-point midpoint drift and a persistent error
            # in the feedback records. The exact path ignores both.
            mid = [round(u * SCALE) + (-1) ** step for u in w]
            after = [float(t) + 2**-24 for t in temp]
            report = run.step(np.array(mid), np.array(after))
            for i in range(2):
                self.assertLessEqual(
                    abs(w[i] - Q(mid[i], SCALE)), Q(report["midpoint_velocity_upper"])
                )
                self.assertLessEqual(
                    abs(v[i] - Q(int(run.v[i]), SCALE)),
                    Q(report["endpoint_velocity_upper"]),
                )
                self.assertLessEqual(
                    abs(x[i] - Q(int(run.x[i]), 4 * SCALE)),
                    Q(report["displacement_upper"]),
                )
                self.assertLessEqual(
                    abs(temp[i] - Q(after[i])), Q(report["cell_heat_error_upper"])
                )
                self.assertLessEqual(Q(run.low[i], _U), temp[i])
                self.assertGreaterEqual(Q(run.high[i], _U), temp[i])
            for j, name in enumerate(CHANNELS[1:]):
                lo, hi = run.heat()[name]
                self.assertLessEqual(max(Q(lo), Q(str(lo))), total[j])
                self.assertGreaterEqual(min(Q(hi), Q(str(hi))), total[j])

    def test_overflow_and_partition_guards(self):
        a = tiny()
        a.share.data[0] = 1
        with self.assertRaisesRegex(ValueError, "partition"):
            _Orbit(a)
        with self.assertRaisesRegex(ValueError, "fixed-point"):
            _Orbit(tiny()).step(np.array([-(1 << 63)]), np.zeros(1))
        run = _Orbit(tiny(k=1))
        with self.assertRaisesRegex(ArithmeticError, "256 bits"):
            for _ in range(20):
                run.step(np.array([SCALE]), np.zeros(1))

    def test_pressure_outward_square_roots(self):
        for r in (-_U, 0, 1, _U // 3, _U, 2 * _U, 117 * _U):
            lower, upper = _pressure(r, False), _pressure(r, True)
            if r <= 0:
                self.assertEqual((lower, upper), (0, 0))
            else:
                # (4U² push(r/U) − 3r²)² = r²(9r² + 16U²).
                square = r**2 * (9 * r**2 + 16 * _U**2)
                self.assertGreaterEqual(lower, 3 * r**2)
                self.assertLessEqual((lower - 3 * r**2) ** 2, square)
                self.assertGreaterEqual((upper - 3 * r**2) ** 2, square)
                self.assertLessEqual(upper - lower, r)

    def test_gas_stencils_and_int64_headroom(self):
        a = assemble(sample()["parameters"])
        g = a.grid
        rng = np.random.default_rng(720)
        raw = rng.integers(-4095, 4096, a.initial.size)
        # Small integers make the finite differences and their squares exact
        # in binary64. Restore the inlet and include gas next to the walls.
        cells = a.centered(raw)
        square = sum(
            (_gradient(g, cells[j], i) - _gradient(g, cells[i], j)) ** 2
            for i, j in ((1, 2), (2, 0), (0, 1))
        )
        peak = Q(float(square[g.material == GAS].max()))
        self.assertEqual(_curl_square(a, raw), peak * 16 / g.n**2)
        # Amplify the same motion close to the 2^52 storage guard.
        self.assertEqual(_curl_square(a, raw << 40), _curl_square(a, raw) << 80)

    def test_field_error_at_each_perturbed_site(self):
        a = assemble(sample()["parameters"])
        g = a.grid
        run = _Orbit(a)
        rng = np.random.default_rng(42)

        def face():
            return rng.integers(-SCALE // 64, SCALE // 64, a.initial.size)

        run.x, run.v, mid = face(), face(), face()
        run.displacement = _U // 1024
        run.endpoint = _U // 2048
        run.midpoint = _U // 4096
        # Cover simultaneous perturbations of every face, so the looser
        # face-sum branch of the volume bound remains active here.
        energy = Q(sum(a.mass2.tolist()), 2 * 2048**2) + Q(
            36 * sum(run.k16), 16 * (1024 * g.tick) ** 2
        )
        run.e = _sqrt_up(energy.numerator * _U**2, energy.denominator)
        intervals, errors = _fields(run, mid)
        gas = g.material.ravel() == GAS
        fluid = g.material.ravel() != SOLID

        def extract(x, v, w):
            strain = g.n * (a.B[: g.cells] @ (x / (SCALE * g.tick)))
            pressure = -a.k16[: g.cells] * strain / (16 * g.n**2)
            z = (a.B @ (w / SCALE))[-a.ports.size :]
            jump = inlet(a.wind[-a.ports.size :] / SCALE - z)[0]
            return {
                "surface": x[g.surface] / (SCALE * g.tick),
                "fluid_pressure": pressure[fluid],
                "volume_min": 1 + strain,
                "gas_curl": curl(g, a.centered(v / SCALE)).ravel()[gas],
                "jump": jump,
            }

        trial = extract(run.x, run.v, mid)
        for _ in range(12):

            def vary(array, divisor):
                return array + rng.choice((-1, 1), array.shape) * (SCALE // divisor)

            altered = extract(vary(run.x, 1024), vary(run.v, 2048), vary(mid, 4096))
            for key, values in altered.items():
                lo, hi = intervals[key]
                actual = values.min() if key == "volume_min" else abs(values).max()
                self.assertLessEqual(lo, actual)
                self.assertGreaterEqual(hi, actual)
                self.assertLessEqual(abs(values - trial[key]).max(), errors[key])

    def test_energy_bound_sharpens_bulk_and_surface(self):
        a = assemble(sample()["parameters"])
        g = a.grid
        run = _Orbit(a)
        # A single surface displacement changes its air and water neighbors
        # with opposite signs. Include every elastic term in its exact norm.
        trial = np.zeros_like(run.x)
        trial[g.surface[0]] = SCALE // 512
        values = (a.B @ trial).tolist()
        square = sum(k * v * v for k, v in zip(run.k16, values, strict=True))
        run.e = _sqrt_up(square * _U**2, 16 * (g.tick * SCALE) ** 2)
        run.displacement = _U // 64
        run.endpoint = run.midpoint = 0
        intervals, errors = _fields(run, np.zeros_like(run.x))
        e = Q(run.e, _U)
        # n=8. The largest fluid lambda is 36, the smallest bulk lambda
        # is 1, and each gravity row has k = 12. Test both enclosure and
        # the sharpened error scale including lattice and output rounding.
        for name, bound in (
            ("volume_min", 1),
            ("fluid_pressure", 6),
            ("surface", 0.29),
        ):
            self.assertLessEqual(errors[name], float(e) * bound * (1 + 1e-12))
        expected = {
            "surface": Q(1, 512 * g.tick),
            "fluid_pressure": Q(36 * g.n, 512 * g.tick),
            "volume_min": 1 - Q(g.n, 512 * g.tick),
        }
        for name, value in expected.items():
            lo, hi = intervals[name]
            self.assertLessEqual(Q(lo), value)
            self.assertGreaterEqual(Q(hi), value)

    def test_archive_replay_and_corruption(self):
        case = sample()
        with TemporaryDirectory() as temp:
            folder = Path(temp)
            (folder / "case.json").write_text(json.dumps(case))
            path = folder / "trajectory.gz"
            with Recorder(path) as rec:
                doc, history, data = study(case["parameters"], 1, 8, False, None, rec)
            doc["trajectory_sha256"] = rec.hexdigest()
            (folder / "summary.json").write_text(json.dumps(doc))
            with patch.object(Stepper, "solve", side_effect=AssertionError):
                report = verify(folder, folder)
            self.assertEqual(report["steps"], len(report["history"]))
            self.assertEqual(report["heat"], report["history"][-1]["heat"])
            self.assertEqual(set(report["heat"]), set(CHANNELS))
            for name, (lo, hi) in report["heat"].items():
                self.assertLess(0, lo)
                self.assertLessEqual(lo, doc["primary"]["heating"][name])
                self.assertGreaterEqual(hi, doc["primary"]["heating"][name])
            for key, val in report["maxima"].items():
                self.assertEqual(val, max(row[key] for row in report["history"]))
            for row, baseline in zip(report["history"], history, strict=True):
                for key in ("gas_curl", "jump", "volume_min", "surface"):
                    lo, hi = row["fields"][key]
                    self.assertLessEqual(lo, baseline[key])
                    self.assertGreaterEqual(hi, baseline[key])
            lo, hi = report["history"][-1]["fields"]["fluid_pressure"]
            peak = abs(data["pressure"][data["material"] != SOLID]).max()
            self.assertLessEqual(lo, peak)
            self.assertGreaterEqual(hi, peak)
            for key, interval in report["fields"].items():
                extreme = min if key == "volume_min" else max
                for i in (0, 1):
                    self.assertEqual(
                        interval[i],
                        extreme(r["fields"][key][i] for r in report["history"]),
                    )
                self.assertEqual(
                    report["field_errors"][key],
                    max(r["field_errors"][key] for r in report["history"]),
                )
            raw = bytearray(gzip.decompress(path.read_bytes()))
            raw[16] ^= 1
            path.write_bytes(gzip.compress(raw))
            with self.assertRaisesRegex(ValueError, "trajectory digest"):
                verify(folder, folder)
