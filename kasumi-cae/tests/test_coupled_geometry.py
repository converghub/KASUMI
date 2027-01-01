"""Independently locate a moving-body case's reference cells and replay its CAD input."""

import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np
import trimesh
from netgen import occ
from scipy.spatial.transform import Rotation

import project as pr
from solvers.coupled_grid import GAS, SOLID, WATER, geometry


def prism():
    # Extrude the concave footprint far from the origin, before normalization.
    xy = [[8, -20], [16, -20], [16, -17.5], [12, -17.5], [12, -15], [8, -15]]
    faces = [[0, 1, 3], [1, 2, 3], [0, 3, 5], [3, 4, 5]]
    mesh = trimesh.creation.extrude_triangulation(np.array(xy), np.array(faces), 6.0)
    return mesh.apply_translation([0, 0, 5])


def parameters():
    return pr.select("coupled", 2) | {
        "size": 0.56,
        "thickness": 0.35,
        "span": 0.42,
        "cx": 1.31,
        "cy": 0.48,
        "cz": 0.47,
        "angle": 23.0,
        "pitch": 17.0,
        "grid": 6,
        "steps": 48,
    }


def expected(p):
    # Test the full z,y,x lattice. Both water levels in these examples round
    # to the third y face. The body takes precedence on either side of it.
    z, y, x = (np.indices((6, 6, 12)) + 0.5) / 6
    xyz = np.column_stack([v.ravel() for v in (x, y, z)])
    delta = xyz - [p["cx"], p["cy"], p["cz"]]
    if p["shape"] == "sphere":
        inside = np.linalg.norm(delta, axis=1) <= p["size"] / 2
    else:
        rotation = Rotation.from_euler("yz", [-17, 23], degrees=True)
        local = rotation.inv().apply(delta)
        inside = np.all(abs(local) <= [0.28, 0.175, 0.21], axis=1)
        if p["shape"] == "solid":
            # A through-cut removes the upper right quadrant of the box.
            inside &= (local[:, 0] <= 0) | (local[:, 1] <= 0)
    return np.where(inside.reshape(y.shape), SOLID, np.where(y < 0.5, WATER, GAS))


class CoupledGeometry(unittest.TestCase):
    def test_cell_centres(self):
        for p, cells in [
            (pr.select("coupled") | {"grid": 6, "fill": 0.43}, 12),
            (parameters() | {"shape": "cuboid"}, 16),
        ]:
            with self.subTest(shape=p["shape"]):
                actual = geometry(pr.checked("coupled", p))
                np.testing.assert_array_equal(actual, expected(p))
                self.assertEqual(np.count_nonzero(actual == SOLID), cells)

    def test_boundary_cells_belong_to_the_closed_body(self):
        # In twentieths, these tests are exact. In binary64, subtracting
        # 0.35 from 0.5 can put a surface point just outside a 0.15 radius.
        z, y, x = 2 * np.indices((10, 10, 20)) + 1
        sphere = (x - 20) ** 2 + (y - 9) ** 2 + (z - 9) ** 2 <= 9
        cube = np.maximum.reduce([abs(x - 20), abs(y - 10), abs(z - 10)]) <= 3
        base = pr.select("coupled", 2) | {
            "grid": 10,
            "size": 0.3,
            "thickness": 0.3,
            "span": 0.3,
            "cx": 1.0,
        }
        origin = occ.Pnt(0, 0, 0)
        with TemporaryDirectory() as tmp:
            for key, body, centre, exact in [
                ("sphere", occ.Sphere(origin, 1), 0.45, sphere),
                ("cuboid", occ.Box(origin, occ.Pnt(1, 1, 1)), 0.5, cube),
            ]:
                with self.subTest(shape=key):
                    p = base | {"cy": centre, "cz": centre}
                    path = Path(tmp) / (key + ".step")
                    body.WriteStep(str(path))
                    imported = geometry(p | {"_geometry": str(path)})
                    np.testing.assert_array_equal(imported == SOLID, exact)
                    np.testing.assert_array_equal(
                        geometry(p | {"shape": key}), imported
                    )

    def test_concave_part(self):
        p = parameters()
        reference = expected(p)
        mesh = prism()
        box = occ.Box(occ.Pnt(8, -20, 5), occ.Pnt(16, -15, 11))
        cut = occ.Box(occ.Pnt(12, -17.5, 4), occ.Pnt(17, -14, 12))
        with TemporaryDirectory() as tmp:
            for suffix in (".obj", ".stl", ".step", ".stp"):
                with self.subTest(suffix=suffix):
                    source = Path(tmp) / ("part" + suffix)
                    if suffix in (".step", ".stp"):
                        (box - cut).WriteStep(str(source))
                    else:
                        mesh.export(source)
                    np.testing.assert_array_equal(
                        geometry(p | {"_geometry": str(source)}), reference
                    )
                    if suffix in (".obj", ".step"):
                        # Keep the missed target at 24 steps as well as the
                        # successful run at 48 steps. Replay uses the saved CAD.
                        steps = 24 if suffix == ".obj" else 48
                        self.check_saved_case(p, steps, source, reference)

    def check_saved_case(self, p, steps, source, reference):
        folder = source.parent / str(steps)
        pr.create(
            folder,
            "coupled",
            p | {"steps": steps},
            suffix=source.suffix,
            payload=source.read_bytes(),
        )
        source.unlink()
        result = pr.execute(folder, lambda *_: None)
        replay = pr.verify(folder)
        self.assertTrue(replay["coupled"])
        self.assertEqual(replay["passed"], steps == 48)
        self.assertEqual(len(replay["missed"]), int(steps == 24))
        point = result["coupled"]["samples"][-1]
        self.assertEqual(result["coupled"]["mesh"], [213, 206, 13])
        self.assertEqual(point["contacts"], 10)
        self.assertEqual(len(point["channels"]), 8)
        for key in ("strain", "curl", "surface"):
            self.assertGreater(point[key], 0)
        for item in point["channels"][:5]:
            self.assertGreater(item["lo"], 0)
        self.assertEqual(
            point["net_error"] <= point["total"]["lo"] / 100,
            steps == 48,
        )
        with np.load(folder / "fields.npz", allow_pickle=False) as data:
            np.testing.assert_array_equal(data["material"], reference)
            self.assertTrue(np.all(data["strain"][reference != SOLID] == 0))

    def test_invalid(self):
        p = parameters()
        with self.assertRaisesRegex(ValueError, "壁"):
            pr.checked("coupled", p | {"shape": "sphere", "cy": 0.28})
        box = p | {"shape": "cuboid"}
        with self.assertRaisesRegex(ValueError, "壁"):
            geometry(box | {"cy": 0.1})
        with self.assertRaisesRegex(ValueError, "厚み"):
            geometry(box | {"thickness": 0.1, "angle": 0.0, "cy": 0.5})
        with self.assertRaisesRegex(ValueError, "1セル"):
            geometry(box | {"cx": 0.29, "angle": 0.0, "pitch": 0.0})
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "part.obj"
            mesh = prism()
            mesh.export(path)
            with self.assertRaisesRegex(ValueError, "壁"):
                geometry(p | {"cy": 0.1, "_geometry": str(path)})
            mesh.update_faces(np.arange(len(mesh.faces) - 1))
            mesh.export(path)
            with self.assertRaisesRegex(ValueError, "閉じた"):
                geometry(p | {"_geometry": str(path)})


if __name__ == "__main__":
    unittest.main()
