"""KASUMI water regression tests and independent three-grid measurements."""

from __future__ import annotations

import hashlib
import json
import math
import shutil
import sys
import unittest
from itertools import combinations, product
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np

_ROOT = Path(__file__).resolve().parents[1]
if __name__ == "__main__":
    sys.path.insert(0, str(_ROOT))

from solvers import water

_BUILD = _ROOT / "build" / "water"


def _preset(index, **values):
    return water.SPEC["presets"][index]["values"] | values


def _metrics(result):
    return {key: value for key, _, _, value in result["metrics"]}


def _missed(result):
    return [
        row
        for row in result["checks"]
        if (row[1] > row[3] if row[2] == "<=" else row[1] < row[3])
    ]


def _read(folder, file):
    return np.genfromtxt(folder / file, delimiter=",", names=True, ndmin=1)


def _study_case(p, folder):
    with TemporaryDirectory(dir=folder) as tmp:
        work = Path(tmp)
        result = water.solve(p, work, lambda *_: None)
        trace = _read(work, "gauges.csv")
        summary = _read(work, "projection.csv")[0]
        for file in work.glob("*.csv"):
            shutil.copyfile(file, folder / file.name)
    metrics = _metrics(result)
    t = trace["time_s"]
    out = {
        "parameters": p,
        "metrics": metrics,
        "checks": result["checks"],
        "failed": _missed(result),
        "projection": {k: float(summary[k]) for k in summary.dtype.names},
        "peak_div_per_s": float(np.max(trace["div_per_s"])),
        "gpu_ms": float(trace["gpu_ms"].sum()),
        "top_alpha": float(trace["top_alpha"].max()),
    }
    if p["mode"] == "still":
        out["force_relative_pct"] = 100 * (
            metrics["wall"] / metrics["static_force"] - 1
        )
        out["ordered_relative_pct"] = 100 * (
            metrics["ordered_force"] / metrics["static_force"] - 1
        )
        for key in ("moment", "moment_mixed", "moment_lower"):
            out[f"{key}_relative_pct"] = 100 * (
                metrics[key] / metrics["static_moment"] - 1
            )
        out["probe_error_Pa"] = metrics["probe"] - metrics["static_probe"]
    if p["mode"] == "wave":
        omega = 2 * math.pi / metrics["wave_theory"]
        k, d = math.pi / p["length"], p["depth"]
        equilibrium = 9.81 * (p["rho"] * d + p["gas"] * (p["length"] / 4 - d))
        amplitude = p["rho"] * omega**2 * p["rise"] / (k * math.sinh(k * d))
        signal = (trace["probe_Pa"] - equilibrium) / amplitude
        out["pressure_rms_pct"] = 100 * float(
            np.sqrt(np.mean((signal - np.cos(omega * t)) ** 2))
        )
        out["amplitude_recovery"] = (
            float(np.interp(metrics["wave_theory"], t, trace["mode_m"])) / p["rise"]
        )
        if "wave_period" in metrics:
            out["period_relative_pct"] = 100 * (
                metrics["wave_period"] / metrics["wave_theory"] - 1
            )
    if p["mode"] in water._MM:
        targets, observed = water._MM[p["mode"]]
        arrivals = {}
        for col in ("front10_m", "front50_m", "front90_m", "front1mm_m"):
            used = (
                water._continuous_front(trace, p["mode"])
                if col == "front50_m"
                else trace
            )
            values, brackets = water._arrival_samples(
                used["time_s"], used[col], p["width"], targets
            )
            case = {"times": values, "max_Z": float(trace[col].max()) / p["width"]}
            if col == "front50_m":
                case["brackets_s"] = brackets
                if p["mode"] == "cylinder":
                    case["cap_Z"] = math.nextafter(
                        metrics["front_cap"] / p["width"], math.inf
                    )
                    case["incomplete_samples"] = int(
                        np.count_nonzero(trace["front50_rays"] < 32)
                    )
                    case["missing_samples"] = int(
                        np.count_nonzero(trace["front50_rays"] == 0)
                    )
                    case["continuous_samples"] = len(used)
                    case["raw_times"] = water._arrival(
                        t, trace[col], p["width"], targets
                    )
            if len(values) == len(observed):
                diff = np.asarray(values) - observed
                case["aligned_pct"] = 100 * float(
                    np.sqrt(np.mean(((diff[1:] - diff[0]) / observed[1:]) ** 2))
                )
                case["raw_pct"] = 100 * float(
                    np.sqrt(np.mean((diff[1:] / observed[1:]) ** 2))
                )
            arrivals[col] = case
        out["arrivals"] = arrivals
        out["max_spread_m"] = float(np.max(trace["front_spread_m"]))
    return out


def _centre_gaps(records):
    """Minimum separation after both recorded loads are allowed to vary.

    Keep every comparable mesh pair, including previously failed checks.
    An unavailable interval is different from two overlapping intervals.
    """
    gaps = []
    for (name, a), (other, b) in combinations(records.items(), 2):
        pa, pb = a["parameters"], b["parameters"]
        if pa["mesh"] == pb["mesh"] or (pa | {"mesh": pb["mesh"]}) != pb:
            continue
        pair = {"cases": [name, other], "gap_m": None}
        x, y = a.get("metrics", {}), b.get("metrics", {})
        if "centre_low" in x and "centre_low" in y:
            gap = max(x["centre_low"], y["centre_low"]) - min(
                x["centre_high"], y["centre_high"]
            )
            pair["gap_m"] = max(0.0, math.nextafter(gap, -math.inf))
        gaps.append(pair)
    return gaps


def _study():
    """Record every check, including incomplete fronts and failed comparisons."""
    outdir = _BUILD / "study"
    outdir.mkdir(exist_ok=True, parents=True)
    with TemporaryDirectory(dir=outdir) as tmp:
        proof = _reference_check(Path(tmp))
        (outdir / "direct-check.json").write_text(
            json.dumps(proof, indent=2, allow_nan=False) + "\n"
        )
    cases = {
        "still": _preset(1),
        "offgrid": _preset(1, depth=0.47),
        "wave": _preset(2),
        "gate": _preset(3),
        "cylinder": _preset(4),
        "bodies": _preset(0),
    }
    runs = [
        (name, p | {"mesh": mesh}) for name, p in cases.items() for mesh in (2, 4, 6)
    ]
    runs += [
        (f"{name}-half-dt", cases[name] | {"mesh": 4, "dt": cases[name]["dt"] / 2})
        for name in ("gate", "cylinder", "wave", "bodies")
    ]
    records = {}
    for name, params in runs:
        tag = f"{name}-{water._GRID[params['mesh'] - 1]}"
        folder = outdir / tag
        folder.mkdir(exist_ok=True)
        try:
            case = _study_case(params | {"frames": 0}, folder)
        except (ArithmeticError, RuntimeError, ValueError, OSError) as error:
            case = {"parameters": params | {"frames": 0}, "failed": [str(error)]}
        records[tag] = case
        print(tag, case["failed"] or "OK", flush=True)
        (outdir / "results.json").write_text(
            json.dumps(records, ensure_ascii=False, allow_nan=False, indent=2) + "\n"
        )
    (outdir / "centre-gaps.json").write_text(
        json.dumps(_centre_gaps(records), indent=2, allow_nan=False) + "\n"
    )
    t = _ROOT.parent / "kasumi-transport"
    files = [
        Path(__file__),
        *(_ROOT / "solvers").glob("water.*"),
        t / "transport.metal",
        t / "Transport.h",
        *(
            t / f
            for f in (
                "Advance.hpp",
                "Clock.hpp",
                "Reading.hpp",
                "Contact.hpp",
                "Transport.hpp",
            )
        ),
        *(
            t / f"{s}.metalh"
            for s in ("Contact", "Water", "Exchange", "Measure", "Projection")
        ),
    ]
    (outdir / "sources.sha256").write_text(
        "".join(
            f"{hashlib.sha256(f.read_bytes()).hexdigest()}  {f.relative_to(_ROOT.parent)}\n"
            for f in sorted(files)
        )
    )
    print(
        f"{sum(not record['failed'] for record in records.values())}/{len(records)} cases met all limits."
    )
    return int(any(case["failed"] for case in records.values()))


class WaterInputs(unittest.TestCase):
    def test_independent_presets_and_output_limits(self):
        for preset in water.SPEC["presets"]:
            self.assertEqual(water.validate(preset["values"]), preset["values"])
        for mesh in range(1, 7):
            for frames in [0, 2, 3, 8, 10, 16]:
                _, _, n, _, count, stride, _ = water._controls(
                    {"mesh": mesh, "frames": frames}
                )
                self.assertEqual(n // 4 % stride, 0)
                self.assertLess(
                    len(water._FIELDS) * n**3 * (1 + count / stride**3), 85_000_000
                )

    def test_out_of_domain(self):
        invalid = [
            {"mesh": 0},
            {"mesh": 1.5},
            {"mesh": "32"},
            {"count": True},
            {"duration": math.nan},
            {"dt": 0.0},
            {"duration": 100.0, "dt": 0.001},
            {"mode": "wave", "depth": 0.1, "rise": 0.1},
            {"rise": 1.1},
            {"mode": "unsupported"},
            {"count": 8, "gap": 0.01},
            {"a": 0.1, "b": 0.02},
            {"by": 0.0},
            {"gap": 4.0},
            {"px": 5.0},
            {"py": 1.1},
            {"pz": 4.1},
            {"x0": 3.2},
            {"z0": 3.2},
            {"frames": 1},
            {"gas": 0.01},
            {"nu": 0.01, "dt": 0.05, "mesh": 6},
            {"mesh": 6, "a": 0.2, "b": 0.2, "count": 1},
        ]
        for values in invalid:
            with self.subTest(values=values), self.assertRaises(ValueError):
                water.validate(values)

    def test_peak_enclosure_retains_potential_change_of_maximizer(self):
        self.assertGreaterEqual(water._sampled_peak_error([10.0, 9.0], [0.1, 2.0]), 1.0)
        self.assertEqual(water._sampled_peak_error([12.0, 10.0], [0.0, 0.0]), 0.0)

    def test_linear_mode_and_first_arrival(self):
        p = _preset(2)
        target = (
            2
            * math.pi
            / math.sqrt(
                (1 - 0.0012)
                / (1 + 0.0012)
                * 9.81
                * math.pi
                / 4
                * math.tanh(math.pi / 8)
            )
        )
        t = np.linspace(0.001, 4.1, 500)
        theoretical, observed, rms = water._wave(
            t, 0.02 * np.cos(2 * math.pi * t / target), p
        )
        self.assertAlmostEqual(theoretical, target)
        self.assertAlmostEqual(observed, target)
        self.assertLess(rms, 1.0e-12)
        values = water._arrival(
            np.arange(5.0), np.array([1.0, 2.0, 1.0, 2.0, 1.0]), 1.0, [1.5, 3.0]
        )
        self.assertEqual(values, [0.5 * math.sqrt(9.81)])

    def test_cylinder_table_5_means(self):
        z, t = water._MM["cylinder"]
        self.assertEqual(t[z.index(3.0)], round((2.02 + 2.02 + 2.09) / 3, 2))
        self.assertEqual(t, (0.8, 1.17, 1.70, 2.04, 2.77, 2.97))

    def test_timing_bounds_share_one_alignment(self):
        # Set sqrt(g/a)=1. Both later arrivals could be aligned exactly
        # separately, but not at one common time. The minimum is interior.
        low, high = water._timing_range(
            [(0.0, 2.0), (1.0, 1.0), (4.0, 4.0)], 9.81, (1.0, 2.0, 3.0)
        )

        def score(x):
            return 100 * math.sqrt(((x / 2) ** 2 + ((2 - x) / 3) ** 2) / 2)

        self.assertAlmostEqual(low, score(8 / 13), places=12)
        self.assertAlmostEqual(high, score(2.0), places=12)
        for x in np.linspace(0.0, 2.0, 41):
            self.assertLessEqual(low, score(x))
            self.assertLessEqual(score(x), high)
        self.assertEqual(
            water._timing_range([(0.0, 1.0), (1.0, 2.0)], 9.81, (1.0, 2.0))[0], 0.0
        )
        with self.assertRaises(ValueError):
            water._timing_range([(0.0, 1.0)], 9.81, (1.0, 2.0))

    def test_missing_azimuth_cannot_create_a_crossing(self):
        trace = np.array(
            [(32, 0.1), (32, 0.2), (31, 0.1), (32, 0.5)],
            dtype=[("front50_rays", int), ("front50_m", float)],
        )
        self.assertEqual(len(water._continuous_front(trace, "gate")), 4)
        self.assertEqual(len(water._continuous_front(trace, "cylinder")), 2)

    def test_pressure_centre_extremum_inside_cell(self):
        # With one half-full cell and a nominal centre at h/2, packing
        # from the bottom or top alone misses the extrema. The two roots
        # have distance x from 1/2 with x = x²/4 + 1/64.
        for sign in (1.0, -1.0):
            low, high = water._pressure_centre(
                [[0.5]], 1.0, 1.0, 2.0, 1.0, sign, sign / 2, 0.0, 0.0
            )
            shift = 2 - math.sqrt(63) / 4
            self.assertAlmostEqual(low, 0.5 - shift, places=14)
            self.assertAlmostEqual(high, 0.5 + shift, places=14)
        self.assertIsNone(
            water._pressure_centre([[0.5]], 1.0, 1.0, 2.0, 1.0, 0.125, 0.1, 0.0, 0.0)
        )
        self.assertIsNone(
            water._pressure_centre([[0.0]], 1.0, 1.0, 2.0, 1.0, -0.125, 0.1, 0.125, 0.0)
        )

    def test_pressure_centre_encloses_discrete_rearrangements(self):
        # Integrate the two density slabs using the primitive y²/2 for
        # force and y³/6 for bottom moment. Try all quarter-cell fills.
        for sign in (1.0, -1.0):
            f, m, ef, em = 2.0 * sign, 0.8 * sign, 0.05, 0.02
            low, high = water._pressure_centre(
                [[0.25], [0.75]], 1.0, 1.0, 2.0, 1.0, f, m, ef, em
            )
            for a, b, u, v in product(
                range(4), combinations(range(4, 8), 3), (-ef, ef), (-em, em)
            ):
                filled = np.zeros(8)
                filled[[a, *b]] = 1
                contrast = filled - np.repeat([0.25, 0.75], 4)
                y = np.arange(9) / 4
                force = f + u + contrast @ np.diff(y**2 / 2)
                moment = m + v + contrast @ np.diff(y**3 / 6)
                self.assertLessEqual(low, moment / force)
                self.assertLessEqual(moment / force, high)

    def test_centre_gaps_require_comparable_inputs(self):
        records = {
            "a": {
                "parameters": _preset(1, mesh=2),
                "failed": ["example"],
                "metrics": {"centre_low": 0.1, "centre_high": 0.2},
            },
            "b": {
                "parameters": _preset(1, mesh=4),
                "metrics": {"centre_low": 0.3, "centre_high": 0.4},
            },
            "c": {
                "parameters": _preset(1, mesh=6),
                "metrics": {"centre_low": 0.2, "centre_high": 0.3},
            },
            "d": {"parameters": _preset(1, mesh=5)},
            "e": {"parameters": _preset(1, mesh=3, depth=0.47)},
        }
        gaps = {tuple(pair["cases"]): pair["gap_m"] for pair in _centre_gaps(records)}
        self.assertEqual(len(gaps), 6)
        self.assertAlmostEqual(gaps["a", "b"], 0.1)
        self.assertEqual(gaps["b", "c"], 0.0)
        self.assertIsNone(gaps["a", "d"])


class WaterMetal(unittest.TestCase):
    def setUp(self):
        self.folder = Path(self.enterContext(TemporaryDirectory(dir=_BUILD)))

    def solve(self, p):
        events = []
        result = water.solve(
            p, self.folder, lambda fraction, _: events.append(fraction)
        )
        self.assertTrue(np.all(np.diff(events) >= 0))
        self.assertEqual(events[-1], 1.0)
        self.assertEqual(result["dim"], 3)
        self.assertIn(water.SPEC["primary"], _metrics(result))
        self.assertIn(water.SPEC["default_field"], [k for k, *_ in result["fields"]])
        json.dumps(result, allow_nan=False)
        return result

    def test_native_rejects_integer_wrap_and_units(self):
        _, args, *_ = water._controls(_preset(1))
        for index, value in [(1, "4294967328"), (2, "4m"), (2, "NaN")]:
            with self.subTest(value=value), self.assertRaises(RuntimeError):
                water._execute(
                    args[:index] + [value] + args[index + 1 :],
                    self.folder,
                    lambda *_: None,
                )

    def test_hydrostatics(self):
        p = _preset(1, mesh=3, rho=825.0, gas=2.5, py=0.115)
        result = self.solve(p)
        v = _metrics(result)
        self.assertFalse(_missed(result))
        self.assertAlmostEqual(v["wall"] / v["static_force"], 1, places=6)
        self.assertAlmostEqual(v["probe"] / v["static_probe"], 1, places=6)
        self.assertLess(abs(v["wall_extra"]), 1.0e-9)
        self.assertEqual(v["point_error"], 0.0)
        self.assertEqual(v["wall_error"], 0.0)
        self.assertEqual(v["moment_error"], 0.0)
        self.assertAlmostEqual(v["moment_mixed"] / v["static_moment"], 1.0, places=6)
        self.assertGreater(v["moment"], v["moment_mixed"])
        with np.load(self.folder / "fields.npz") as fields:
            self.assertEqual(fields["liquid"].shape, (64, 16, 64))
            self.assertEqual(float(fields["speed"].max()), 0.0)
            self.assertLess(np.max(abs(fields["nonhydrostatic"])), 1.0e-9)
            y = fields["y"]
            pressure = 9.81 * (
                p["gas"] * (1 - y) + (p["rho"] - p["gas"]) * np.maximum(0.5 - y, 0)
            )
            np.testing.assert_allclose(
                fields["pressure"][0, :, 0], pressure, rtol=2.0e-7
            )

    def test_relative_density_invariance(self):
        p = _preset(0, mesh=1, duration=0.04, dt=0.01, frames=0)
        results = []
        for rho in (1000.0, 850.0):
            r = self.solve(p | {"rho": rho, "gas": rho * 0.0012})
            with np.load(self.folder / "fields.npz") as fields:
                results.append(
                    (
                        _metrics(r)["wall"] / rho,
                        fields["pressure"] / rho,
                        fields["speed"],
                    )
                )
        for a, b in zip(*results):
            np.testing.assert_allclose(a, b, rtol=3.0e-7, atol=1.0e-8)

    def test_unresolved_surface_and_pressure_extremes(self):
        result = self.solve(_preset(1, mesh=2, depth=0.47, py=0.46))
        v = _metrics(result)
        # A failed midpoint check must remain visible after reconstructing
        # vertically ordered liquid in the partially filled layer.
        self.assertIn("静水荷重の理論差", [row[0] for row in _missed(result)])
        self.assertGreater(v["wall_reorder"], 30.0)
        self.assertAlmostEqual(v["ordered_force"], v["static_force"], delta=0.001)
        self.assertAlmostEqual(v["probe_lower"], v["static_probe"], delta=0.001)
        self.assertLess(v["probe_lower"], v["probe"])
        self.assertLess(v["probe"], v["probe_upper"])
        self.assertGreaterEqual(v["peak_combined"], v["peak_error"])
        self.assertAlmostEqual(v["moment_lower"], v["static_moment"], delta=0.001)
        self.assertLess(v["moment_lower"], v["moment_mixed"])
        self.assertLess(v["moment_mixed"], v["moment_upper"])
        self.assertAlmostEqual(
            v["centre_low"], v["moment_lower"] / v["ordered_force"], places=12
        )
        self.assertAlmostEqual(
            v["centre_high"],
            v["moment_upper"] / (v["wall"] + v["wall_reorder"]),
            places=12,
        )
        self.assertGreater(
            v["centre_low"], v["moment_lower"] / (v["wall"] + v["wall_reorder"])
        )
        self.assertLess(v["centre_high"], v["moment_upper"] / v["ordered_force"])

    def test_ordered_moments_match_layer_integrals(self):
        # Integrate y²/2 times the density over each reordered slab. This
        # independent check does not use the midpoint correction formula.
        p = _preset(1, mesh=2, depth=0.47, rho=852.0, gas=7.0)
        v = _metrics(self.solve(p))
        info = _read(self.folder, "projection.csv")[0]
        gas, rho, h = (info[key] for key in ("rho_gas_kgm3", "rho_liquid_kgm3", "h_m"))
        with np.load(self.folder / "fields.npz") as fields:
            alpha = fields["liquid"][:, :, -1].astype(float)
        j = np.arange(alpha.shape[1])
        slab = (j + 1) ** 3 - j**3
        for key, water_volume in (
            ("lower", (j + alpha) ** 3 - j**3),
            ("mixed", alpha * slab),
            ("upper", (j + 1) ** 3 - (j + 1 - alpha) ** 3),
        ):
            integrated = (
                info["g_mps2"]
                * h**4
                * np.sum(gas * slab + (rho - gas) * water_volume)
                / 6
            )
            self.assertAlmostEqual(v["moment_" + key], integrated, delta=1.0e-9)

    def test_buoyancy_and_neutral_immersion(self):
        for sg in (0.75, 1.0, 1.5):
            self.solve(_preset(1, mesh=2, count=1, sg=sg, duration=0.06))
            motion = _read(self.folder, "bodies.csv")
            self.assertEqual(motion["time_s"][0], 0.0)
            change = motion["y_m"][-1] - motion["y_m"][0]
            self.assertEqual(np.sign(change), np.sign(1.0 - sg))
            if sg == 1:
                np.testing.assert_array_equal(motion["uy_mps"], 0.0)

    def test_time_split_and_incomplete_arrival(self):
        result = self.solve(
            _preset(3, mesh=1, dt=0.02, duration=0.14, cycles=2, frames=0)
        )
        trace = _read(self.folder, "gauges.csv")
        self.assertGreater(trace["parts"].max(), 1)
        self.assertGreater(trace["min_dt_s"].min(), 0.0001)
        self.assertLessEqual(trace["residual_ratio"].max(), 1.0)
        self.assertLessEqual(trace["imbalance"].max(), 1.0e-5)
        self.assertNotIn("mm_rms", _metrics(result))
        self.assertIn("観測した実験評価点の数", [row[0] for row in _missed(result)])

    def test_cylindrical_initial_area(self):
        result = self.solve(_preset(4, mesh=2, duration=0.005, frames=0))
        self.assertAlmostEqual(
            _metrics(result)["volume"] / (math.pi * 0.05715**3 / 4), 1.0, places=6
        )
        trace = _read(self.folder, "gauges.csv")
        self.assertTrue((trace["front10_m"] >= trace["front50_m"]).all())
        self.assertTrue((trace["front50_m"] >= trace["front90_m"]).all())
        self.assertLess(abs(trace["front50_m"][0] - 0.05715), 0.4572 / 48)
        self.assertTrue((trace["front50_m"] <= trace["front50_cap_m"]).all())
        self.assertTrue((trace["front50_rays"] == 32).all())

    def test_radial_interpolation_and_all_angle_cap(self):
        from scipy.interpolate import RegularGridInterpolator
        from scipy.optimize import brentq

        p = _preset(4, mesh=2, frames=0, duration=0.1)
        v = _metrics(self.solve(p))
        trace = _read(self.folder, "gauges.csv")
        with np.load(self.folder / "fields.npz") as data:
            bed = data["liquid"][:, 0, :].astype(float)
            x = data["x"]
        h, n = v["h"], len(x)
        active = np.argwhere(bed >= 0.5)
        upper = np.linalg.norm(np.minimum(n, active + 1.5) * h, axis=1).max()
        self.assertGreaterEqual(trace["front50_cap_m"][-1], upper)
        self.assertAlmostEqual(trace["front50_cap_m"][-1], upper, places=13)
        interpolate = RegularGridInterpolator((x, x), bed)
        radii = []
        for angle in (np.arange(32) + 0.5) * np.pi / 64:
            ray = np.array([np.sin(angle), np.cos(angle)])

            def level(r, ray=ray):
                xy = np.clip(np.asarray(r)[..., None] * ray, x[0], x[-1])
                return interpolate(xy) - 0.5

            r = np.linspace(0.0, n * h / ray.max(), 4097)
            i = np.flatnonzero(level(r) >= 0)[-1]
            radii.append(brentq(lambda x: level(x).item(), r[i], r[i + 1]))
        self.assertAlmostEqual(trace["front50_m"][-1], np.mean(radii), places=11)
        self.assertAlmostEqual(trace["front_spread_m"][-1], np.ptp(radii), places=11)

    def test_thin_film_does_not_pass_as_complete(self):
        p = _preset(4, mesh=2, frames=0)
        result = self.solve(p)
        v = _metrics(result)
        self.assertIn("観測した実験評価点の数", [row[0] for row in _missed(result)])
        self.assertNotIn("mm_rms", v)
        self.assertLess(v["front_cap"], 2.56 * p["width"])
        trace = _read(self.folder, "gauges.csv")
        self.assertTrue((trace["front50_m"] <= trace["front50_cap_m"]).all())
        self.assertEqual(trace["front50_rays"][-1], 0.0)
        self.assertEqual(trace["front50_cap_m"][-1], 0.0)
        self.assertGreater(trace["front1mm_m"][-1], 0.0)
        self.assertTrue(any("全方位で到達不能" in note for note in result["notes"]))

    def test_gate_failure_persists_inside_timing_brackets(self):
        result = self.solve(_preset(3, mesh=2, frames=0))
        v = _metrics(result)
        self.assertIn("先端到達時間と実験の差", [row[0] for row in _missed(result)])
        self.assertGreater(v["mm_time_low"], 5.0)
        self.assertLessEqual(v["mm_time_low"], v["mm_rms"])
        self.assertLessEqual(v["mm_rms"], v["mm_time_high"])
        self.assertLess(
            v["mm_1mm"], 5.0
        )  # Sensitivity only. The failed primary check must remain.

    def test_frames_and_probe(self):
        h = 4 / 96
        p = _preset(0, duration=0.048, px=h * 10.5, py=h * 3.5, pz=h * 34.5)
        result = self.solve(p)
        self.assertEqual(len(result["frames"]), p["frames"])
        self.assertLess(
            sum(f.stat().st_size for f in self.folder.iterdir()), 100_000_000
        )
        self.assertTrue(np.all(np.diff([t for _, t in result["frames"]]) > 0))
        name, end = result["frames"][-1]
        self.assertAlmostEqual(end, p["duration"])
        with (
            np.load(self.folder / "fields.npz") as full,
            np.load(self.folder / name) as last,
        ):
            self.assertEqual(set(full), set(last))
            for k, *_ in result["fields"]:
                avg = (
                    full[k]
                    .reshape(48, 2, 12, 2, 48, 2)
                    .mean(axis=(1, 3, 5), dtype=float)
                )
                np.testing.assert_allclose(avg, last[k], rtol=1.0e-6, atol=1.0e-4)
            np.testing.assert_allclose(
                full["pressure"],
                full["hydrostatic"] + full["nonhydrostatic"],
                atol=0.001,
            )
            self.assertAlmostEqual(
                float(full["pressure"][34, 3, 10]),
                _metrics(result)["probe"],
                delta=0.001,
            )
        wall = (self.folder / "wall.vtk").read_text().splitlines()
        self.assertIn("CELL_DATA 2304", wall)
        offset = wall.index("SCALARS pressure_Pa double 1") + 2
        total = sum(map(float, wall[offset : offset + 2304]))
        actual = total * _metrics(result)["h"] ** 2
        self.assertAlmostEqual(actual, _metrics(result)["wall"], delta=0.001)
        tracks = (self.folder / "tracks.vtk").read_text().splitlines()
        offset = tracks.index("CELLS 24 72") + 1
        self.assertEqual(tracks[offset : offset + 2], ["2 0 2", "2 1 3"])

    def test_independent_pressure_solve(self):
        """A numerical cross-check, separate from the error proof in docs/water.md."""
        check = _reference_check(self.folder)
        self.assertLess(check["direct_max_residual_mps"], 1.0e-9)
        for actual, bound in (
            ("pressure_Pa", "pressure_bound_Pa"),
            ("force_N", "force_bound_N"),
            ("moment_Nm", "moment_bound_Nm"),
        ):
            self.assertGreater(check[actual], 0.0)
            self.assertLess(check[actual], check[bound])
        self.assertLessEqual(check["force_bound_N"], check["coarse_bound_N"])
        self.assertLessEqual(
            check["residual_mps"], check["residual_bound_mps"] * (1 + 1.0e-8)
        )
        self.assertLess(check["wall_consistency_N"], 5.0e-9)
        self.assertLess(check["moment_consistency_Nm"], 5.0e-9)


def _reference_check(folder):
    from scipy.sparse import coo_matrix, diags
    from scipy.sparse.linalg import spsolve

    params = _preset(0, mesh=1, duration=0.12, dt=0.01, cycles=2, frames=0)
    _, args, n, *_ = water._controls(params, audit=True)
    water._execute(args, folder, lambda *_: None)
    m = n // 4
    size = n * m * n
    raw = np.fromfile(folder / "projection.bin", np.float32).astype(float)
    star = raw[: 4 * size].reshape(size, 4)[:, :3]
    weight = raw[4 * size : 8 * size].reshape(size, 4)[:, :3]
    potential = raw[8 * size :: 2]
    cells, axis = np.nonzero(weight > 0)
    other = cells + np.array([1, n, m * n])[axis]
    edges = np.arange(len(cells))
    D = coo_matrix(
        (np.repeat([1.0, -1.0], len(edges)), (np.r_[cells, other], np.tile(edges, 2))),
        shape=(size, len(edges)),
    ).tocsr()
    A = D @ diags(weight[cells, axis]) @ D.T
    rhs = -D @ star[cells, axis]
    reference = np.r_[spsolve(A[:-1, :-1].tocsc(), rhs[:-1]), 0.0]
    stats = _read(folder, "projection.csv")[0]
    gauges = _read(folder, "gauges.csv")[-1]
    h = stats["h_m"]
    scale = stats["rho_liquid_kgm3"] * h / gauges["dt_last_s"]

    def gauge(v):
        field = v.reshape(n, m, n)
        return scale * (field - field[:, -1, :].mean())

    delta = gauge(potential - reference)
    # Check the actual layer-minimum restoration and lid gauge independently.
    raw = np.fromfile(folder / "fields.f32", np.float32).reshape(-1, n, m, n)
    alpha = raw[0].astype(float)
    gas, liquid, g = stats["rho_gas_kgm3"], stats["rho_liquid_kgm3"], stats["g_mps2"]
    steps = (gas + (liquid - gas) * alpha.min(axis=(0, 2))) * g * h
    base = np.cumsum(steps[::-1])[::-1] - 0.5 * steps
    base += (
        0.5 * g * h * (liquid - gas) * (alpha[:, -1, :].mean() - alpha[:, -1, :].min())
    )
    pressure = gauge(potential) + base[np.newaxis, :, np.newaxis]
    np.testing.assert_allclose(raw[1], pressure, rtol=1.0e-6, atol=1.0e-5)
    return {
        "direct_max_residual_mps": float(abs(A @ reference - rhs).max()),
        "residual_mps": float(np.linalg.norm(A @ potential - rhs)),
        "residual_bound_mps": float(stats["residual_mps"]),
        "pressure_Pa": float(np.max(abs(delta))),
        "pressure_bound_Pa": float(stats["pressure_error_Pa"]),
        "force_N": float(abs(delta[:, :, -1].sum() * h * h)),
        "force_bound_N": float(stats["force_error_N"]),
        "coarse_bound_N": float(stats["coarse_error_N"]),
        "wall_consistency_N": float(
            abs(pressure[:, :, -1].sum() * h * h - gauges["wall_N"])
        ),
        "moment_Nm": float(abs(np.sum(delta[:, :, -1] * (np.arange(m) + 0.5)) * h**3)),
        "moment_bound_Nm": float(stats["moment_error_Nm"]),
        "moment_consistency_Nm": float(
            abs(
                np.sum(pressure[:, :, -1] * (np.arange(m) + 0.5)) * h**3
                - gauges["wall_moment_Nm"]
            )
        ),
    }


if __name__ == "__main__":
    if sys.argv[1:] == ["--study"]:
        sys.exit(_study())
    unittest.main()
