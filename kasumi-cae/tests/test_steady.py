"""CAD normalization, simplex file semantics and independent solution checks."""

import base64
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from xml.etree import ElementTree as ET

import netgen.occ as oc
import numpy as np

import project as pr
from solvers.geometry import channel, file_body, outline, solid_bounds
from solvers.steady import physical, solve

HERE = Path(__file__).resolve().parents[1]


class Geometry(unittest.TestCase):
    def test_step_control_polygon_is_not_size(self):
        # A Bezier roof reaches h/2 above the eaves. Its mean rise is h/3.
        with TemporaryDirectory() as folder:
            for h in [2.0, 0.8]:
                file = Path(folder) / f"c{h}.step"
                a, b, c, d, e = [
                    oc.Pnt(x, y, 0)
                    for x, y in [(0, 0), (1, 0), (1, 0.1), (0.5, h + 0.1), (0, 0.1)]
                ]
                wire = oc.Wire(
                    [
                        oc.Segment(a, b),
                        oc.Segment(b, c),
                        oc.BezierCurve([c, d, e]),
                        oc.Segment(e, a),
                    ]
                )
                oc.Face(wire).Extrude(oc.Vec(0, 0, 0.5)).WriteStep(str(file))
                scaled = file_body(file, 0.225)
                ext = np.array([1.0, 0.1 + h / 2, 0.5])
                factor = 0.225 / ext.max()
                np.testing.assert_allclose(
                    solid_bounds(scaled), np.outer([-0.5, 0.5], ext * factor), atol=1e-8
                )
                self.assertAlmostEqual(
                    scaled.mass, (0.1 + h / 3) * 0.5 * factor**3, places=9
                )

    def test_obj_and_stl(self):
        import trimesh

        obj = HERE / "examples" / "bevel.obj"
        mesh = trimesh.load_mesh(obj, process=True)
        with TemporaryDirectory() as folder:
            binary = Path(folder) / "bevel.stl"
            mesh.export(binary)
            for f in (obj, binary):
                shape = file_body(f, 0.4)
                exact = (2 * 1.4 - 2 * 0.35**2) * 1.6 * 0.2**3
                self.assertAlmostEqual(shape.mass, exact, places=8)
                np.testing.assert_allclose(
                    solid_bounds(shape),
                    np.outer([-0.2, 0.2], [1.0, 0.7, 0.8]),
                    atol=1e-7,
                )
            cut = Path(folder) / "open.obj"
            cut.write_text("\n".join(obj.read_text().splitlines()[:-1]) + "\n")
            with self.assertRaisesRegex(ValueError, "閉じた"):
                file_body(cut, 0.4)

    def test_outline_and_placement(self):
        profile = HERE / "examples" / "lens.csv"
        xy = np.loadtxt(profile, skiprows=1, delimiter=",")
        area = (
            abs(
                np.sum(
                    xy[:, 0] * np.roll(xy[:, 1], 1) - xy[:, 1] * np.roll(xy[:, 0], 1)
                )
            )
            / 2
        )
        self.assertAlmostEqual(outline(profile, 0.5).mass, area / 16)
        with TemporaryDirectory() as folder:
            f = Path(folder) / "cross.csv"
            f.write_text("0,0\n1,1\n0,1\n1,0\n")
            with self.assertRaises(ValueError):
                outline(f, 0.5)
        p = pr.select("aero", 4) | {
            "_geometry": str(profile),
            "angle": 30.0,
            "cx": 0.01,
        }
        with self.assertRaisesRegex(ValueError, "壁"):
            channel(p)

    def test_grid_cost_guard(self):
        p = pr.select("aero", 2) | {"levels": 3, "resolution": 10}
        with self.assertRaisesRegex(ValueError, "予定格子"):
            channel(p)


def read_vtu(path):
    result = {}
    for node in ET.parse(path).iter("DataArray"):
        packet = base64.b64decode(node.text, validate=True)
        if int.from_bytes(packet[:4], "little") != len(packet) - 4:
            raise ValueError("VTK byte count")
        dtype = {"Float64": "<f8", "Int32": "<i4", "UInt8": "u1"}[node.attrib["type"]]
        vals = np.frombuffer(packet[4:], dtype=dtype)
        count = int(node.attrib["NumberOfComponents"])
        result[node.attrib["Name"]] = vals.reshape(-1, count) if count > 1 else vals
    return result


class FlowChecks(unittest.TestCase):
    def test_direct_schur(self):
        p = pr.select("aero", 0) | {"levels": 0}
        a, _, _ = physical(p | {"linear": "direct"})
        b, _, _ = physical(p | {"linear": "schur"})
        self.assertGreater(sum(b.iters), 0)
        for x, y in [(a.u, b.u), (a.p, b.p), (a.force, b.force)]:
            np.testing.assert_allclose(x, y, rtol=1e-7, atol=5e-9)

    def test_negative_temperature_between_nodes(self):
        p = pr.select("thermal", 3) | {
            "heating": "flux",
            "heat_flux": -163303.658,
            "viscous": "off",
            "resolution": 4,
        }
        with (
            TemporaryDirectory() as folder,
            self.assertRaisesRegex(RuntimeError, "絶対零度"),
        ):
            solve("thermal", p, Path(folder), lambda *_: None)

    def test_negative_temperature_away_from_samples(self):
        # All P2 nodes, cubature points and display samples are positive.
        p = pr.select("thermal", 3) | {
            "heating": "flux",
            "heat_flux": -390242.22454,
            "viscous": "off",
            "resolution": 6,
            "cp": 1000.0,
        }
        with (
            TemporaryDirectory() as folder,
            self.assertRaisesRegex(RuntimeError, "絶対零度"),
        ):
            solve("thermal", p, Path(folder), lambda *_: None)

    def test_dissipation_excluded_from_heat(self):
        p = pr.select("thermal", 3) | {
            "heating": "flux",
            "heat_flux": 0.0,
            "viscous": "off",
            "resolution": 6,
        }
        with TemporaryDirectory() as folder:
            report = solve("thermal", p, Path(folder), lambda *_: None)
            with np.load(Path(folder) / "fields.npz") as fields:
                self.assertGreater(np.nanmax(fields["dissipation"]), 0)
                np.testing.assert_allclose(
                    fields["temperature"][np.isfinite(fields["temperature"])], p["Tin"]
                )
            label = next(row[1] for row in report["fields"] if row[0] == "dissipation")
            self.assertIn("熱源から除外", label)
            self.assertEqual(
                next(row[-1] for row in report["metrics"] if row[0] == "qvisc"), 0
            )

    def test_no_silently_ignored_heat(self):
        p = pr.select("thermal", 3)
        for params in [{"viscous": "off"}, {"generation": 1e6}]:
            with self.assertRaisesRegex(ValueError, "体積発熱"):
                pr.checked("thermal", p | params)

    def test_vtu_and_developed_solution(self):
        for model, i, d in [("thermal", 3, 2), ("pipe", 2, 3)]:
            p = pr.select(model, i)
            with TemporaryDirectory() as folder:
                report = solve(model, p, Path(folder), lambda *_: None)
                g = read_vtu(Path(folder) / "flow.vtu")
                v = {m[0]: m[3] for m in report["metrics"]}
                self.assertTrue(pr.summary(report)["passed"])
                self.assertEqual(len(g["types"]), v["cells"])
                self.assertTrue((g["types"] == (22 if d == 2 else 24)).all())
                self.assertTrue((g["Jacobian_ratio_lower"] > 0).all())
                nodes = g["connectivity"].reshape(len(g["types"]), -1)
                ends = [(0, 1), (1, 2), (2, 0)] + (
                    [(0, 3), (1, 3), (2, 3)] if d == 3 else []
                )
                points = g["Coordinates_m"][nodes[:, : d + 1], :d]
                jac = np.linalg.det(points[:, 1:] - points[:, 0:1])
                self.assertTrue(np.all(jac > 0))
                self.assertAlmostEqual(
                    jac.sum() / (2 if d == 2 else 6),
                    0.104 if d == 2 else 0.002,
                    places=11,
                )
                np.testing.assert_array_equal(
                    g["offsets"], np.arange(1, len(nodes) + 1) * nodes.shape[1]
                )
                for k, (a, b) in enumerate(ends, d + 1):
                    for label in ("Coordinates_m", "Pressure_Pa"):
                        arr = g[label][nodes]
                        np.testing.assert_allclose(
                            arr[:, k],
                            (arr[:, a] + arr[:, b]) / 2,
                            rtol=1e-10,
                            atol=1e-11,
                        )
                if d == 2:
                    y = g["Coordinates_m"][:, 1] / p["height"]
                    np.testing.assert_allclose(
                        g["Velocity_m_per_s"][:, 0], 6 * y * (1 - y), atol=2e-9
                    )
                    self.assertAlmostEqual(v["qvisc"], 312.0, places=7)
                    self.assertLess(v["rms"], 0.002)
                    self.assertLess(abs(v["heatdef"]), 1e-6)
                    self.assertGreater(g["Temperature_K"].max(), 300.7)
                else:
                    self.assertLess(v["dp_gap"], 1.0)
                    self.assertAlmostEqual(v["flow"], 0.0002, places=11)


if __name__ == "__main__":
    unittest.main()
