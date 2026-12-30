"""Moving interfaces, material coordinates and binary display data."""

import io
import json
import math
import unittest
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np

import local_server
import project
from solvers.impact_core import evaluate
from solvers.impact_fields import (
    FIELDS,
    frames,
    mid,
    positions,
    samples,
    sampling_notes,
    vtk,
)


def case(preset=0, **overrides):
    p = project.checked("impact", project.select("impact", preset) | overrides)
    return p, evaluate(p)[0]


class Sampling(unittest.TestCase):
    def test_thin_liquid_movie_and_terminal_grid(self):
        p, r = case(depth=0.001)
        self.assertEqual(sampling_notes(r, frames(r), p), [])
        for name, t in frames(r) + [("fields.npz", mid(r.finish))]:
            with self.subTest(frame=name):
                full = name == "fields.npz"
                with np.errstate(all="raise"):
                    f = samples(p, r, t, full)
                x, mat = f["x"], f["material"][0, 0]
                self.assertEqual(len(x), 576 if full else 288)
                self.assertEqual((x[0], x[-1]), (mid(r.left), mid(r.right)))
                self.assertTrue(np.all(np.diff(x) > 0))
                for material in (1, 2, 3):
                    self.assertGreater(np.count_nonzero(mat == material), 16)
                # Hand solution: both contacts move with speed 1 after
                # their respective collision. The water front moves at 2.
                left, right = max(0.0, t), 0.001 + max(0.0, t - 0.0005)
                self.assertAlmostEqual(
                    np.trapezoid((mat == 2).astype(float), x), right - left, 17
                )
                jumps = np.flatnonzero(mat[1:] != mat[:-1])
                np.testing.assert_allclose(x[jumps], [left, right], atol=0, rtol=5e-16)
                for j in jumps:
                    self.assertEqual(x[j + 1], math.nextafter(x[j], math.inf))
                if 0 < t < 0.0005:
                    for lower, upper, density in [(left, 2 * t, 4), (2 * t, right, 2)]:
                        inside = (x > lower) & (x < upper)
                        self.assertGreater(np.count_nonzero(inside), 16)
                        np.testing.assert_array_equal(
                            f["density"][0, 0, inside], density
                        )
                if t > 0.0005:
                    loaded = (x > right) & (x < 0.001 + 2 * (t - 0.0005))
                    self.assertGreater(np.count_nonzero(loaded), 16)
                    np.testing.assert_array_equal(f["compression"][0, 0, loaded], 0.5)

    def test_expansion_profiles_at_small_depth(self):
        p, r = case(2, depth=0.001, pad=100.0)
        for _, t in frames(r)[17:]:
            with np.errstate(all="raise"):
                f = samples(p, r, t, False)
            x, a = f["x"], positions(r, t)
            for phase, wave, origin, age in [
                ("gas", r.gas, 0, t),
                ("liquid", r.liquid, p["depth"], t - mid(r.arrival)),
            ]:
                with self.subTest(phase=phase, time=t):
                    # Evaluate the independent head-based similarity form.
                    mask = (x > a[phase + "_head"]) & (x < a[phase + "_tail"])
                    self.assertGreaterEqual(np.count_nonzero(mask), 16)
                    state = wave.post
                    xi = (x[mask] - origin) / age
                    g, c = mid(state.g), mid(state.c)
                    sound = c - (g - 1) / (g + 1) * (xi - mid(wave.rear))
                    rho = mid(state.rho) * (sound / c) ** (2 / (g - 1))
                    effective = mid(state.P) * (sound / c) ** (2 * g / (g - 1))
                    temp = effective / ((g - 1) * rho * mid(state.cv))
                    energy = (effective / (g - 1) + mid(state.pinf)) / rho + mid(
                        state.q
                    )
                    expected = {
                        "pressure": effective - mid(state.pinf),
                        "density": rho,
                        "ux": xi + sound,
                        "temperature": temp * (1.5 if phase == "liquid" else 1.0),
                        "energy": energy,
                    }
                    for key, ref in expected.items():
                        np.testing.assert_allclose(
                            f[key][0, 0, mask], ref, rtol=2e-13, atol=0, err_msg=key
                        )
                    if phase == "liquid":
                        np.testing.assert_array_equal(f["viscous"][0, 0, mask], 0)
                        self.assertTrue(np.all(f["drag"][0, 0, mask] > 0))

    def test_collision_and_exact_return_do_not_create_extra_regions(self):
        for k in (0.4, 1.0, 1.6):
            p, r = case(2, solid_ratio=k, fraction=1.0)
            at_plate = positions(r, mid(r.arrival))
            self.assertEqual(at_plate["water"], mid(r.depth))
            t = mid(r.finish)
            a = positions(r, t)
            self.assertEqual(a["liquid_head"], a["gas_face"])
            self.assertEqual(sampling_notes(r, frames(r), p), [])
            f = samples(p, r, t, True)
            j = np.flatnonzero(f["material"][0, 0] == 2)[0]
            if k < 1:
                self.assertEqual(f["viscous"][0, 0, j], 0)
            else:
                self.assertEqual(f["pressure"][0, 0, j], mid(r.liquid.out.p))

    def test_label_compression_and_vorticity(self):
        p, r = case(curl=-1000, tolerance=0.001)
        # The incident label -1/2 reaches the shock at -1/4. Its
        # distance to the gas-liquid interface then halves.
        for t, center, factor in [
            (-0.5, -0.5, 1),
            (0.0, -0.25, 2),
            (mid(r.finish), mid(r.finish) - 0.25, 2),
        ]:
            f = samples(p, r, t, False)
            j = np.flatnonzero(f["x"] == center).item()
            self.assertEqual(f["compression"][0, 0, j], 1 / factor)
            self.assertEqual(f["vorticity"][0, 0, j], p["curl"] * factor)
            self.assertEqual(f["uz"][0, 0, j], p["mach"])
            self.assertAlmostEqual(f["vorticity"].max(), -p["curl"] * factor / 8)

    def test_vortex_center_inside_fan(self):
        p, r = case(2, lead=0.8, curl=1000, tolerance=0.001)
        t = mid(r.finish)
        f = samples(p, r, t, False)
        a = positions(r, t)
        inside = (f["x"] > a["gas_head"]) & (f["x"] < a["gas_tail"])
        ratio = f["density"][0, 0, inside] / p["gas_density"]
        label = ratio * (f["x"][inside] - t * f["ux"][0, 0, inside])
        j = np.argmin(abs(label - mid(r.gas.source.s * r.start / 2)))
        self.assertAlmostEqual(label[j], mid(r.gas.source.s * r.start / 2), 14)
        specific = f["vorticity"][0, 0, inside] / ratio
        self.assertAlmostEqual(specific[j], p["curl"], 10)

    def test_extremely_small_pressure_preserves_curl_tails(self):
        p, r = case(pressure=1e-200)
        t = mid(r.finish)
        with np.errstate(all="raise"):
            f = samples(p, r, t, True)
        last = np.flatnonzero(f["material"][0, 0] == 1)[-1]
        # At the contact the material label is zero. Compute the
        # otherwise overflowing rational function exactly.
        p0 = Fraction("1e-200")
        s2 = (3 + p0) / p0
        ratio = (2 * p0 + 6) / (2 * p0 + 2)
        curl = 2 * ratio * (1 - s2) / (1 + s2) ** 2
        self.assertAlmostEqual(f["vorticity"][0, 0, last] / float(curl), 1, 14)
        self.assertTrue(np.all(f["vorticity"][0, 0, :last] < 0))
        self.assertTrue(np.all(np.isfinite(f["temperature"])))
        self.assertIn("渦の中心", "".join(sampling_notes(r, frames(r), p)))

    def test_temperature_limit_and_subnormal_mach_drive(self):
        p, r = case(pressure=1e-320)
        with self.assertRaisesRegex(ValueError, "温度.*倍精度"):
            samples(p, r, mid(r.finish), True)
        p, r = case(pressure=1e-320, drive="mach")
        self.assertIn("固体波～右端", "".join(sampling_notes(r, frames(r), p)))
        with np.errstate(all="raise"):
            for _, t in frames(r):
                f = samples(p, r, t, False)
                self.assertTrue(np.all(np.isfinite(f["vorticity"])))
                self.assertTrue(np.all(f["temperature"] > 0))
                self.assertTrue(np.any(f["material"] == 2))

    def test_unresolvable_fan_has_diagnostic(self):
        p, r = case(solid_ratio=math.nextafter(1, 0))
        self.assertEqual(r.liquid.mode, -1)
        self.assertIn("液体膨張扇", "".join(sampling_notes(r, frames(r), p)))
        with np.errstate(all="raise"):
            for _, t in frames(r):
                f = samples(p, r, t, False)
                self.assertTrue(np.all(np.diff(f["x"]) > 0))
                self.assertTrue(np.any(f["material"] == 2))

    def test_subnormal_stiffness_does_not_erase_fan_energy(self):
        p, r = case(
            pressure=0, offset=1, liquid_offset=1e-320, ratio=0.1, solid_ratio=0.1
        )
        with np.errstate(all="raise"):
            f = samples(p, r, mid(r.finish), True)
        fan = (f["viscous"] == 0) & (f["material"] == 2)
        self.assertTrue(np.any(fan))
        self.assertTrue(np.all(f["energy"][fan] > 0))
        np.testing.assert_allclose(
            f["energy"][fan], f["pressure"][fan] / f["density"][fan], rtol=2e-14
        )

    def test_density_weighting_precedes_decay_underflow(self):
        p, r = case(depth=49.4, pressure=0.01, drive="mach", solid_ratio=0.5)
        drift = p["drift"] * math.exp(-mid(r.span))
        self.assertEqual(drift**2, 0)
        with np.errstate(all="raise"):
            f = samples(p, r, mid(r.finish), True)
        fan = (f["viscous"][0, 0] == 0) & (f["material"][0, 0] == 2)
        self.assertTrue(np.any(fan))
        expected = np.array(
            [
                float(Fraction(rho) * Fraction(drift) ** 2)
                for rho in f["density"][0, 0, fan]
            ]
        )
        self.assertTrue(np.all(expected > 0))
        np.testing.assert_array_equal(f["drag"][0, 0, fan], expected)
        np.testing.assert_array_equal(f["flux"][0, 0, fan], -expected)
        np.testing.assert_array_equal(f["flux"][0, -1, fan], expected)


class SavedData(unittest.TestCase):
    def test_center_slice_keeps_the_same_slip_sheet(self):
        root = Path(self.enterContext(TemporaryDirectory()))
        p, r = case()
        report = {"dim": 3, "fields": FIELDS, "impact": {}}
        for full in (False, True):
            f = samples(p, r, mid(r.finish), full)
            np.testing.assert_array_equal(f["y"], -f["y"][::-1])
            np.savez(root / "fields.npz", **f)
            q = {"axis": "y", "position": "0.5", "field": "uz"}
            header, _ = local_server.picture(root, report, q).split(b"\n", 1)
            meta = json.loads(header)
            self.assertGreater(meta["height"], 0)
            self.assertEqual(meta["index"], len(f["y"]) // 2)

    def test_track_liquid_is_the_nearest_interior_plane_at_every_frame(self):
        root = Path(self.enterContext(TemporaryDirectory()))
        p, r = case(2, depth=0.001, pad=100.0)
        report = {"dim": 3, "fields": FIELDS, "impact": {}, "frames": frames(r)}
        for j, (name, t) in enumerate(report["frames"]):
            with self.subTest(frame=name):
                f = samples(p, r, t, False)
                np.savez(root / name, **{k: f[k] for k in ("x", "y", "z", "material")})
                q = {
                    "field": "material",
                    "frame": str(j),
                    "axis": "x",
                    "position": "0",
                    "track": "liquid",
                }
                header, body = local_server.picture(root, report, q).split(b"\n", 1)
                meta = json.loads(header)
                left, right = meta["liquidBounds"]
                self.assertLess(left, meta["height"])
                self.assertLess(meta["height"], right)
                # Check nearest point using exact distances on the binary axis.
                nearest = min(
                    (x for x in f["x"] if left < x < right),
                    key=lambda x: abs(
                        2 * Fraction(x) - Fraction(left) - Fraction(right)
                    ),
                )
                self.assertEqual(meta["height"], nearest)
                plane = np.frombuffer(body, "<f8")[sum(meta["size"]) :]
                np.testing.assert_array_equal(plane, 2)

    def test_tracking_single_sample_and_missing_liquid(self):
        root = Path(self.enterContext(TemporaryDirectory()))
        report = {"dim": 3, "fields": FIELDS, "impact": {}}
        q = {"field": "material", "axis": "x", "position": "0", "track": "liquid"}
        for phase in (2, 3):
            x = np.array([0, 1, math.nextafter(1, math.inf), 2])
            rows = np.broadcast_to([1.0, 1.0, phase, 3.0], (2, 2, 4))
            np.savez(root / "fields.npz", x=x, y=[-1, 1], z=[0, 1], material=rows)
            if phase == 2:
                header, _ = local_server.picture(root, report, q).split(b"\n", 1)
                self.assertEqual(json.loads(header)["index"], 2)
            else:
                with self.assertRaisesRegex(ValueError, "液相の標本"):
                    local_server.picture(root, report, q)
            # y and z cuts still use their own physical positions.
            for axis in "yz":
                buf = local_server.picture(root, report, q | {"axis": axis})
                self.assertEqual(json.loads(buf.split(b"\n", 1)[0])["index"], 0)

    def test_recorded_axes_and_three_physical_slices(self):
        root = Path(self.enterContext(TemporaryDirectory()))
        p, r = case(depth=0.001, pressure=1e-200)
        f = samples(p, r, mid(r.finish), True)
        np.savez(root / "fields.npz", **f)
        report = {"dim": 3, "fields": FIELDS, "impact": {}}
        stream = io.BytesIO()
        vtk(stream, f)
        raw = stream.getvalue().split(b"X_COORDINATES 576 double\n", 1)[1]
        np.testing.assert_array_equal(np.frombuffer(raw, ">f8", 576), f["x"])
        liquid = f["x"][f["material"][0, 0] == 2]
        middle = liquid[len(liquid) // 2]
        position = (middle - f["x"][0]) / (f["x"][-1] - f["x"][0])
        for axis, pos in [("x", position), ("y", 0.24), ("z", 0.9)]:
            for field in ("material", "temperature", "vorticity"):
                with self.subTest(axis=axis, field=field):
                    q = {"axis": axis, "position": str(pos), "field": field}
                    data = local_server.picture(root, report, q)
                    header, payload = data.split(b"\n", 1)
                    meta = json.loads(header)
                    self.assertEqual(meta["dtype"], "float64")
                    self.assertIs(meta["rectilinear"], True)
                    pair = "xyz".replace(axis, "")
                    self.assertEqual(meta["axes"], pair)
                    normal = f[axis]
                    self.assertEqual(meta["normalRange"], [normal[0], normal[-1]])
                    faces = positions(r, mid(r.finish))
                    self.assertEqual(
                        meta["liquidBounds"], [faces["gas_face"], faces["solid_face"]]
                    )
                    target = normal[0] + pos * (normal[-1] - normal[0])
                    index = int(np.argmin(abs(normal - target)))
                    self.assertEqual(meta["height"], normal[index])
                    self.assertEqual(meta["index"], index)
                    if axis == "x":
                        self.assertEqual(meta["height"], middle)
                        self.assertNotEqual(index, round(pos * (len(normal) - 1)))
                    expected = [f[c] for c in pair] + [
                        np.take(f[k], index, axis="zyx".index(axis)).ravel()
                        for k in [field, "u" + pair[0], "u" + pair[1]]
                    ]
                    np.testing.assert_array_equal(
                        np.frombuffer(payload, "<f8"), np.concatenate(expected)
                    )

    def test_legacy_payload_keeps_float32(self):
        a = np.array([1.0, 3.5, -5.25])
        self.assertEqual(
            local_server.packet({}, [a]), b"{}\n" + a.astype("<f4").tobytes()
        )
