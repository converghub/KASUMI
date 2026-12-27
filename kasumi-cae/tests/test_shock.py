"""Regression checks and an optional multi-grid study for solvers.shock."""

import csv
import json
import math
import os
import re
import subprocess
import sys
import time
import unittest
from dataclasses import replace
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
if __name__ == "__main__":
    sys.path.insert(0, str(ROOT))

import itertools

from solvers import shock
from solvers.shock_bounds import (
    blend_certificate,
    blend_packet,
    certify_mixing,
    pair_mixing,
)
from solvers.shock_core import Transport
from solvers.shock_reference import oblique_shock, shock_tube, tube_averages

PRESETS = {p["values"]["case"]: p["values"] for p in shock.SPEC["presets"]}

# Olson et al., Metrologia (2018), doi:10.1088/1681-7575/aaad1b, Table 1.
# First event in each pressure group. kPa, kPa, measured Mach, k=1 uncertainty.
NITROGEN = (
    (346.37, 99.63, 1.268, 0.009),
    (394.91, 100.02, 1.302, 0.003),
    (690.15, 100.29, 1.439, 0.002),
    (795.23, 99.34, 1.492, 0.007),
)


def nitrogen(shot, n):
    high, low, _, _ = shot
    return PRESETS["tube"] | {
        "nx": n,
        "gas_R": 296.8,
        "T0": 293.15,
        "p0": high * 1000,
        "length": 4.0,
        "ratio_p": low / high,
        "ratio_rho": low / high,
        "probe": 3.37,
        "probe_gap": 0.2,
        "end_time": 0.00352,
    }


def missed(result):
    return [
        a for a in result["checks"] if (a[1] > a[3] if a[2] == "<=" else a[1] < a[3])
    ]


def metrics(result):
    return {name: value for name, _, _, value in result["metrics"]}


def replay_cap(samples, gamma, pressure):
    """Independent exact evaluation using Fraction per arithmetic operation."""
    values = []
    for row in np.moveaxis(samples.reshape(4, -1, samples.shape[-1]), 0, 2):
        for left, right in itertools.pairwise(row):
            r, u, v, a = map(Fraction, left)
            s, w, t, b = map(Fraction, right)
            kinetic = (r + s) * ((u - w) ** 2 + (v - t) ** 2) / 16
            ink = Fraction(gamma) * max(1, 1 / min(a, b)) * (a - b) ** 2 / 8
            values.append(Fraction(pressure) * (kinetic + ink))
    return max(values)


class ShockTests(unittest.TestCase):
    def simulate(self, case, **changes):
        work = TemporaryDirectory()
        self.addCleanup(work.cleanup)
        path = Path(work.name)
        fractions = []
        result = shock.solve(
            PRESETS[case] | changes, path, lambda v, _: fractions.append(v)
        )
        self.assertTrue(np.all(np.diff(fractions) >= 0))
        self.assertEqual(fractions[-1], 1.0)
        self.assertTrue(all(0 <= v <= 1 for v in fractions))
        json.dumps(result, allow_nan=False)
        self.assertIn(shock.SPEC["primary"], metrics(result))
        self.assertIn(
            shock.SPEC["default_field"], {name for name, *_ in result["fields"]}
        )
        budget = json.loads((path / "shock-budget.json").read_text())
        with np.load(path / "fields.npz") as files:
            fields = dict(files)
        for name in ("x", "y"):
            self.assertTrue((np.diff(fields[name]) > 0).all())
        for name, *_ in result["fields"]:
            values = fields[name]
            self.assertEqual(values.shape, (len(fields["y"]), len(fields["x"])))
            self.assertTrue(np.isfinite(values).all())
            if result["dim"] == 1:
                np.testing.assert_array_equal(values[0], values[1])
        for c in result["curves"]:
            self.assertTrue(2 <= len(c["data"]) <= 4000)
        for item in budget["runs"].values():
            self.assertLess(max(map(abs, item["residual_nd"])), 5.0e-11)
            self.assertGreater(min(item["stage_minima_nd"].values()), 0)
            b = item["budget_si"]
            i = (
                b["work"]
                + b["stream"]
                + b["diffusion"]
                + b["coupling"]
                + b["correction"]
                + b["stage"]
                + b["adv"]
                - b["phi"]
            )
            h = (
                b["work_h"]
                + b["stream_h"]
                + b["diffusion"]
                + b["diffusion_z"]
                + b["coupling_h"]
                + b["correction_h"]
                + b["stage"]
                + b["stage_z"]
                + b["adv_h"]
                - b["phi_h"]
            )
            tol = 1.0e-9 * max(1.0, abs(b["work"]), abs(b["diffusion"]))
            self.assertAlmostEqual(i, b["net_internal"], delta=tol)
            self.assertAlmostEqual(h, b["net_excess"], delta=tol)
        return path, result, fields, budget

    def test_nparc_oblique_jump_and_numerical_load(self):
        m = oblique_shock(2.5, math.radians(15), 1.4)
        np.testing.assert_allclose(
            [
                math.degrees(m.beta),
                m.mach,
                m.pressure,
                m.density,
                m.pressure / m.density,
            ],
            [36.94490, 1.873526, 2.467500, 1.866549, 1.321958],
            rtol=0.0,
            atol=5.0e-6,
        )
        path, result, fields, audit = self.simulate("wedge")
        self.assertFalse(missed(result))
        q = metrics(result)
        self.assertAlmostEqual(q["beta"], 36.94490, delta=0.01)
        self.assertAlmostEqual(q["wall_ratio"], 2.467500, delta=0.001)
        self.assertAlmostEqual(q["m2"], 1.873526, delta=0.001)
        wall = np.loadtxt(path / "wall.csv", delimiter=",", skiprows=1)
        self.assertAlmostEqual(q["load"], np.mean(wall[:, 2]), places=7)
        self.assertEqual(fields["pressure"].shape, (192, 193))
        x = np.loadtxt(path / "mix-input.csv", delimiter=",", skiprows=1).T
        c = audit["merge"]
        self.assertEqual(
            Fraction(int(c["numerator"]), int(c["denominator"])),
            replay_cap(x, c["gamma"], c["pressure_Pa"]),
        )

    def test_reference_never_supplies_a_wedge_state(self):
        ref = oblique_shock(2.5, math.radians(15), 1.4)
        _, a, wa, _ = self.simulate("wedge", nx=64)
        with patch(
            "solvers.shock_cases.oblique_shock",
            return_value=replace(ref, pressure=3.5, density=3.0, heat=ref.heat * 2),
        ):
            _, b, wb, _ = self.simulate("wedge", nx=64)
        for key in wa:
            np.testing.assert_array_equal(wa[key], wb[key])
        self.assertEqual(metrics(a)["p2"], metrics(b)["p2"])
        self.assertTrue(missed(b))

    def test_sod_state_and_exact_cell_projection(self):
        w = shock_tube(0.1, 0.125, 1.4)
        self.assertAlmostEqual(w.pressure, 0.3031301781, places=9)
        self.assertAlmostEqual(w.velocity, 0.9274526200, places=9)
        self.assertAlmostEqual(w.speed, 1.7521557320, places=9)
        self.assertAlmostEqual(w.density_r, 0.2655737117, places=9)
        for n in (65, 256, 512):
            rho, _, projected = tube_averages(n, 0.2, 0.1, 0.125, 1.4, w)
            self.assertAlmostEqual(rho.mean(), 0.5625, places=12)
            self.assertGreater(projected, 0.2 * w.rate)
        _, result, _, _ = self.simulate("tube")
        self.assertFalse(missed(result))
        q = metrics(result)
        self.assertAlmostEqual(q["front"], 0.5 + 0.2 * w.speed, delta=0.001)
        self.assertAlmostEqual(q["p2"], 101325 * w.pressure, delta=5.0)
        self.assertAlmostEqual(
            q["heat_error"], q["projection"] + q["discrete"], places=9
        )
        self.assertNotAlmostEqual(q["llf"], q["heat_error"], places=2)

    def test_sensor_speed_from_exported_traces(self):
        args = nitrogen(NITROGEN[0], 512)
        path, result, _, _ = self.simulate(
            "tube", **{k: v for k, v in args.items() if k != "case"}
        )
        q = metrics(result)
        data = np.loadtxt(path / "probe.csv", skiprows=1, delimiter=",")
        times = []
        for trace in data[:, 1:].T:
            half = (trace[0] + q["p2"]) / 2
            j = np.flatnonzero(trace >= half)[0]
            times.append(np.interp(half, trace[j - 1 : j + 1], data[j - 1 : j + 1, 0]))
        dt = np.diff(times)
        v = np.mean([0.2 / dt[0], 0.2 / dt[1], 0.4 / sum(dt)])
        self.assertAlmostEqual(v, q["u_tof"], places=8)
        self.assertAlmostEqual(
            q["mach_tof"], v / math.sqrt(1.4 * 296.8 * 293.15), places=10
        )

    def test_exact_contact_and_zero_angle(self):
        _, _, w, _ = self.simulate("tube", nx=81, ratio_p=1.0, scheme="rusanov")
        self.assertLess(abs(w["pressure"] - 101325).max(), 1.0e-8)
        self.assertLess(abs(w["excess"]).max(), 1.0e-8)
        self.assertGreater(w["density"][0, 50], w["density"][0, -1])
        _, result, _, _ = self.simulate("wedge", nx=64, angle=0.0)
        self.assertLess(abs(metrics(result)["load"]), 1.0e-7)
        self.assertNotIn("beta", metrics(result))

    def test_refinement_at_fixed_physical_time_or_length(self):
        for case in ("tube", "wedge"):
            errors = []
            for n in (80, 160, 320):
                _, result, _, _ = self.simulate(case, nx=n)
                data = metrics(result)
                pressure = next(
                    item[1]
                    for item in result["checks"]
                    if item[0] == "静圧分布の相対 L1 差"
                )
                errors.append((pressure, abs(data["heat_error"])))
            ratios = np.asarray(errors[1:]) / np.asarray(errors[:-1])
            self.assertLess(ratios.max(), 0.8)

    def test_scale_invariance_of_wedge_load_and_heat(self):
        _, first, field, _ = self.simulate("wedge", nx=64)
        _, second, other, _ = self.simulate("wedge", nx=64, length=2.0, p0=202650.0)
        np.testing.assert_array_equal(field["pressure"] * 2, other["pressure"])
        np.testing.assert_array_equal(field["mach"], other["mach"])
        for k in ("heat", "drag", "load"):
            self.assertAlmostEqual(metrics(second)[k], metrics(first)[k] * 4, places=6)

    def test_no_vortex_no_contrast(self):
        _, result, fields, budget = self.simulate("vortex", nx=65, sigma=0.0)
        self.assertEqual(len(budget["runs"]), 4)
        self.assertLess(abs(metrics(result)["interaction"]), 1.0e-8)
        self.assertLess(abs(fields["interaction"]).max(), 1.0e-6)

    def test_matched_vortex_controls(self):
        path, result, fields, budget = self.simulate("vortex")
        self.assertFalse(missed(result))
        steps = {run["steps"] for run in budget["runs"].values()}
        self.assertEqual(len(steps), 1)
        history = np.loadtxt(path / "interaction.csv", delimiter=",", skiprows=1)
        np.testing.assert_allclose(
            history[:, -1],
            history[:, 1] - history[:, 2] - history[:, 3] + history[:, 4],
            rtol=1.0e-10,
            atol=1.0e-10,
        )
        np.testing.assert_allclose(
            metrics(result)["mean_dp"], abs(fields["interaction"]).mean()
        )
        self.assertGreater(metrics(result)["mean_dp"], 0.0)
        self.assertGreater(abs(fields["vorticity"]).max(), 0.0)

    def test_interval_cap_against_fraction(self):
        rng = np.random.default_rng(571)
        w = rng.uniform(0.01, 4.0, (5, 7, 13))
        w[1:3] -= 2.0
        for g in (1.1, 1.4, 1.67, 2.0):
            v = w[[0, 1, 2, 4]]
            cap = certify_mixing(v, g, 101325.0)
            gap, sharp = pair_mixing(w, g)
            self.assertGreaterEqual(gap.min(), -1.0e-12)
            self.assertTrue(np.all(gap <= sharp + 1.0e-12))
            oracle = replay_cap(v, g, 101325.0)
            self.assertEqual(
                oracle, Fraction(int(cap["numerator"]), int(cap["denominator"]))
            )
            self.assertGreaterEqual(Fraction(cap["upper_binary64"]), oracle)
            self.assertLess(
                Fraction(math.nextafter(cap["upper_binary64"], -math.inf)), oracle
            )

    def test_all_accepted_blends_against_fraction(self):
        rng = np.random.default_rng(1208)
        a, c = rng.uniform(0.06, 2.0, (2, 5, 7, 13))
        a[1:3] -= 1.5
        c[1:3] -= 0.25
        c[1, :3, :3] = a[1, :3, :3]
        row = blend_packet(a, c)
        bits, top, low, *sums = row
        for key, val in zip((1, 2, 4), sums):
            exact = sum(
                (Fraction(x) - Fraction(y)) ** 2
                for x, y in zip(a[key].flat, c[key].flat)
            )
            self.assertGreaterEqual(Fraction(val, 1 << (2 * bits)), exact)
        self.assertGreaterEqual(top, max(a[0].max(), c[0].max()))
        self.assertLessEqual(low, min(a[4].min(), c[4].min()))
        path, result, _, budget = self.simulate("tube", nx=97)
        b = budget["blend"]
        with (path / "blend.csv").open() as f:
            rows = [
                (
                    int(r["bits"]),
                    float(r["rho_max"]),
                    float(r["z_min"]),
                    int(r["du2"]),
                    int(r["dv2"]),
                    int(r["dz2"]),
                )
                for r in csv.DictReader(f)
            ]
        self.assertEqual(len(rows), budget["runs"]["main"]["steps"])
        check = blend_certificate(
            rows,
            b["gamma"],
            b["pressure_Pa"],
            b["length_m"],
            b["cell_count"],
            b["planar"],
        )
        self.assertEqual(b, check | {"measured": metrics(result)["blend"]})
        bound = Fraction(int(b["numerator"]), int(b["denominator"]))
        independent = Fraction()
        for bits, r, z, du, dv, dz in rows:
            kinetic = Fraction(r) * (du + dv)
            passive = Fraction(b["gamma"]) * max(1, 1 / Fraction(z)) * dz
            independent += (kinetic + passive) / (8 * 4**bits)
        independent *= (
            Fraction(b["pressure_Pa"]) * Fraction(b["length_m"]) / b["cell_count"]
        )
        self.assertGreaterEqual(bound, independent)
        self.assertGreaterEqual(bound, Fraction(b["measured"]))
        self.assertLess(bound - independent, Fraction(1, 10**10))

    def test_rusanov_decomposition_and_failed_step_rollback(self):
        rng = np.random.default_rng(801)
        for kind in ("wedge", "tube", "vortex"):
            init = np.array([1.0, 4.0, -0.3, 1.0, 1.0])
            shape = (5, 7, 13) if kind == "vortex" else (5, 13)
            w = init.reshape((5,) + (1,) * (len(shape) - 1)) + rng.uniform(
                -0.2, 0.2, shape
            )
            op = Transport(1.4, 1 / 13, kind, init, False, 1 / 14)
            start = op.integrals(w)
            final, _, _ = op.step(w, op.conserved(w), op.step_limit(w))
            self.assertLess(abs(op.book.correction), 1.0e-13)
            self.assertLess(abs(op.book.correction_h), 1.0e-13)
            self.assertGreater(op.book.diffusion, 0.0)
            self.assertGreater(op.book.diffusion_z, 0.0)
            self.assertLess(
                abs(op.book.residuals(start, op.integrals(final))).max(), 1.0e-12
            )
        init = np.array([1.0, 0.0, 0.0, 1.0, 1.0])
        w = np.repeat(init[:, None], 64, axis=1)
        w[0, 32:], w[3, 32:] = 0.125, 0.1
        w[4, 32:] = 0.1 ** (1 / 1.4)
        a, b = (
            Transport(1.4, 1 / 64, "tube", init, h, trace_blend=True)
            for h in (True, False)
        )
        final, _, step = a.step(w, a.conserved(w), 16 * a.step_limit(w))
        self.assertGreater(a.rejections, 0)
        self.assertEqual(a.steps, 1)
        self.assertEqual(a.fallbacks, 1)
        first, _, _ = b.step(w, b.conserved(w), step)
        np.testing.assert_array_equal(first, final)
        self.assertEqual(a.packets, b.packets)
        self.assertEqual(len(a.packets), 1)
        for key, value in vars(a.book).items():
            np.testing.assert_array_equal(value, getattr(b.book, key))

    def test_invalid_inputs_fail_with_advice(self):
        for args in (
            {"case": "tube", "ratio_p": math.nan},
            {"case": "tube", "end_time": 1.0},
            {"case": "tube", "probe": 0.8, "probe_gap": 0.3},
            {"case": "wedge", "mach": 1.2, "angle": 25.0},
            {"case": "vortex", "nx": 512},
            {"case": "vortex", "end_time": 1.0},
        ):
            with (
                self.subTest(**args),
                TemporaryDirectory() as tmp,
                self.assertRaises(ValueError),
            ):
                shock.solve(args, Path(tmp), lambda *_: None)


def study():
    """Publish every solve, including failed engineering checks, in one JSON file."""
    folder = ROOT / "build" / "shock"
    folder.mkdir(parents=True, exist_ok=True)
    records = {}

    def evaluate(tag, p, shot=None):
        started = time.perf_counter()
        with TemporaryDirectory(dir=folder) as tmp:
            result = shock.solve(p, Path(tmp), lambda *_: None)
            seconds = time.perf_counter() - started
            audit = json.loads((Path(tmp) / "shock-budget.json").read_text())
        q = metrics(result)
        rec = {
            "parameters": p,
            "metrics": q,
            "checks": result["checks"],
            "failed": missed(result),
            "seconds": seconds,
            "audit": audit,
        }
        if shot is not None:
            high, low, mach, uncertainty = shot

            def ideal(hi, lo):
                return shock_tube(lo / hi, lo / hi, 1.4).speed / math.sqrt(1.4)

            rec["lab"] = {
                "measured_mach": mach,
                "k1_mach": uncertainty,
                "ideal_mach": ideal(high, low),
                "pressure_range_sensitivity": [
                    ideal(high - 1, low + 1),
                    ideal(high + 1, low - 1),
                ],
                "relative_lab_pct": 100 * (q["mach_tof"] / mach - 1),
                "relative_ideal_pct": 100 * (q["mach_tof"] / ideal(high, low) - 1),
            }
        records[tag] = rec
        print(
            tag,
            f"{seconds:.3f}s",
            ", ".join(a[0] for a in rec["failed"]) or "OK",
            flush=True,
        )
        (folder / "study.json").write_text(
            json.dumps(records, indent=2, ensure_ascii=False, allow_nan=False) + "\n",
            encoding="utf-8",
        )

    for case, levels, base_levels in (
        ("wedge", (96, 192, 384, 768), (96, 192, 384)),
        ("tube", (160, 320, 640, 1024), (160, 320, 640)),
        ("vortex", (64, 96, 128, 192, 256, 320), (96, 192)),
    ):
        for scheme, grids in (("muscl", levels), ("rusanov", base_levels)):
            for n in grids:
                evaluate(
                    f"{case}-{scheme}-{n}", PRESETS[case] | {"nx": n, "scheme": scheme}
                )
    for i, shot in enumerate(NITROGEN):
        for n in (128, 256, 512, 1024):
            evaluate(f"nitrogen-{i + 1}-{n}", nitrogen(shot, n), shot)
    for m, a, g in ((2.0, 10.0, 1.4), (3.5, 8.0, 1.3), (5.0, 22.0, 1.4)):
        for n in (96, 192, 384):
            evaluate(
                f"turn-{m:g}-{n}",
                PRESETS["wedge"] | {"nx": n, "mach": m, "angle": a, "gamma": g},
            )
    failed = sum(bool(item["failed"]) for item in records.values())
    print(f"{len(records) - failed}/{len(records)} runs passed all numerical screens.")
    print("Lab discrepancies are recorded separately in study.json.")
    return int(failed > 0)


def formal():
    """Check the literate source and replay it with the repository auditor."""
    base = ROOT / "build" / "shock" / "proof"
    base.mkdir(parents=True, exist_ok=True)
    paper = (ROOT / "docs" / "shock.md").read_text(encoding="utf-8")
    if paper.count("```lean\n") != 1:
        raise ValueError("expected one Lean listing in the article")
    code = paper.split("```lean\n")[1].split("\n```")[0] + "\n"
    named = re.findall(r"^theorem (\w+)", code, re.MULTILINE)
    anchors = re.findall(r"^#print axioms (\S+)", code, re.MULTILINE)
    external = re.findall(r"^import (\S+)", code, re.MULTILINE)
    if (
        not named
        or sorted(anchors) != sorted(f"Kasumi.ShockMerge.{n}" for n in named)
        or not all(dep.startswith("Mathlib.") for dep in external)
        or re.search(
            r"\b(sorry|admit|axiom|unsafe|partial|native_decide|implemented_by)\b", code
        )
    ):
        raise ValueError("check payload and theorem anchors")
    src = base / "ShockMerge.lean"
    src.write_text(code, encoding="utf-8")
    toolbox = ROOT.parent / "research" / "proofs"
    audit = base / "ShockAudit.lean"
    audit.write_text(
        "import Lean\nimport ShockMerge\n"
        "def auditedModules : Array Lean.Name := #[`ShockMerge]\n"
        "def declarations : Array Lean.Name := #["
        + ",".join("`" + a for a in anchors)
        + "]\n"
        + (toolbox / "Audit.lean.in").read_text(),
        encoding="utf-8",
    )
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "2"
    # A partially built Lake project can lack e.g. Pow.Deriv. Prepare
    # missing dependencies in a separate tree without editing mathlib.
    mathlib = Path(".lake/packages/mathlib")
    if mathlib.is_dir():
        rev = subprocess.check_output(
            ["git", "-C", mathlib, "rev-parse", "HEAD"], text=True
        ).strip()
        if rev != "c44e0c8ee63ca166450922a373c7409c5d26b00b":
            raise ValueError("Use the pinned mathlib revision in docs/shock.md")
        extra = base / ("mathlib-" + rev)
        subprocess.run(
            [sys.executable, toolbox / "mathdeps.py", extra, *external],
            check=True,
            env=env,
        )
        env["LEAN_PATH"] = str(extra) + os.pathsep + env.get("LEAN_PATH", "")
    env["LEAN_PATH"] = str(base) + os.pathsep + env.get("LEAN_PATH", "")

    def lean(log, *args):
        process = subprocess.run(
            ["lean", "--trust=0", *args],
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            env=env,
            check=False,
        )
        (base / log).write_text(process.stdout, encoding="utf-8")
        if process.returncode:
            raise RuntimeError(process.stdout)
        return process.stdout

    print(lean("version.log", "--version").strip())
    manifest = lean(
        "axioms.log",
        "-R",
        base,
        "-DwarningAsError=true",
        "-o",
        base / "ShockMerge.olean",
        src,
    )
    if any(f"'{a}' depends on axioms:" not in manifest for a in anchors):
        raise RuntimeError(manifest)
    counts = lean("audit.log", audit)
    replay = lean(
        "replay.log", "--run", toolbox / "Replay.lean", "ShockMerge", *external
    )
    audited = re.findall(r"^AUDIT (.+)$", counts, re.MULTILINE)
    if (
        len(audited) != 1
        or "REPLAY ShockMerge\n" not in replay
        or audited != re.findall(r"^KERNEL (.+)$", replay, re.MULTILINE)
    ):
        raise RuntimeError(counts + replay)
    print(f"Named source theorems {len(named)}")
    print(counts.partition("THEOREM TYPES")[0].strip(), replay.strip(), sep="\n")


if __name__ == "__main__":
    if sys.argv[1:] == ["--lean"]:
        sys.exit(formal())
    if sys.argv[1:] == ["--study"]:
        sys.exit(study())
    unittest.main()
