"""Read back every material point, independent of the VTK writer."""

import hashlib
import io
import json
import unittest
from decimal import Decimal, localcontext
from fractions import Fraction as F
from pathlib import Path
from tempfile import TemporaryDirectory

from solvers import mixed, mixed_grid


def read_grid(path):
    with path.open(encoding="ascii") as stream:

        def row():
            return stream.readline().split()

        assert stream.readline().strip() == "# vtk DataFile Version 4.2"
        title = stream.readline().strip()
        assert row() == ["ASCII"]
        assert row() == ["DATASET", "STRUCTURED_GRID"]
        name, *dims = row()
        assert name == "DIMENSIONS"
        nx, ny, nz = map(int, dims)
        n = nx * ny * nz
        assert row() == ["POINTS", str(n), "double"]

        def vectors():
            return [tuple(map(float, row())) for _ in range(n)]

        fields = {"points": vectors()}
        assert row() == ["POINT_DATA", str(n)]
        for components in iter(row, []):
            kind, name, storage, *length = components
            assert name not in fields
            if kind == "VECTORS":
                assert storage == "double"
                fields[name] = vectors()
            else:
                assert kind == "SCALARS" and length == ["1"]
                assert row() == ["LOOKUP_TABLE", "default"]
                read = int if storage == "int" else float
                fields[name] = [read(stream.readline()) for _ in range(n)]
    return title, (nx, ny, nz), fields


def full_profile(x):
    """Use the full profile, including bands omitted by the VTK writer."""
    if x <= 0:
        return F(0)
    n = 0
    while x * 2 ** (n + 1) < F(3, 4):
        n += 1
    t = 2 - abs(8 * (x * 2 ** (n + 1) - 1))
    if t <= 0:
        return F(0)
    height = F(1, 2 ** (n * (n + 2)))
    if t >= 1:
        return height
    with localcontext() as ctx:
        ctx.prec = 90
        u = Decimal(t.numerator) / t.denominator
        a = (-1 / u).exp()
        return height * F(a / (a + (-1 / (1 - u)).exp()))


class LakeExport(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        output = io.BytesIO()
        cls.data = mixed.run(steps=32, modes=2, trace=output)
        cls.trace = output.getvalue()

    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name)
        self.json = self.base / "mixed.json"
        self.panels = self.base / "panels.jsonl"
        self.target = self.base / "lake.vtk"
        self.json.write_text(mixed.encode(self.data), encoding="ascii")
        self.panels.write_bytes(self.trace)

    def test_all_values(self):
        # Non-dyadic samples force binary64 rounding at rest and in motion.
        # The uniform grid with 16 cells also hits the first omitted center.
        for frame, cells in ((0, 6), (7, 14), (16, 16)):
            with self.subTest(frame=frame, cells=cells):
                self.check_grid(frame, cells)

    def check_grid(self, frame, cells):
        mixed_grid.export(self.base, self.target, frame, cells)
        title, dims, d = read_grid(self.target)
        self.assertIn(f"t={F(frame, 512)} ", title)
        line = [F(i, cells) * 2 - 1 for i in range(cells + 1)]
        xs = sorted(
            set(line) | {F(1, 2), F(1, 4), F(13, 32), F(19, 32), F(13, 64), F(19, 64)}
        )
        self.assertEqual(dims, (len(xs), len(line), len(line)))
        self.assertEqual(set(d["phase"]), {0, 1, 2})
        f = self.data["active"]["frames"][frame]

        def axes(x, keys):
            phi = full_profile(x)
            a, b, h = (f[key] for key in keys)
            return [
                (F(0), F(a[i] + (1 + x * x) * b[i], 2**112), F(h[i] * phi, 2**112))
                for i in (0, 1)
            ]

        motion = {x: (axes(x, "abh"), axes(x, "xyc")) for x in xs}
        for i, p in enumerate(d["points"]):
            x = xs[i % len(xs)]
            y = line[i // len(xs) % len(line)]
            z = line[i // (len(xs) * len(line))]
            self.assertEqual(d["label"][i], tuple(map(float, (x, y, z))))
            phase = (
                2
                if (2 * x + 1) ** 2 + (2 * y + 1) ** 2 + 4 * z * z <= F(1, 4)
                else int(y <= 0)
            )
            self.assertEqual(d["phase"][i], phase)
            position = F(d["position_error"][i])
            velocity = F(d["velocity_error"][i])
            self.assertLess(position, F(1, 1000))
            self.assertLess(velocity, F(1, 1000))
            for delta, speed in zip(*motion[x], strict=True):
                for j, label in enumerate((x, y, z)):
                    self.assertLessEqual(abs(F(p[j]) - label - delta[j]), position)
                    self.assertLessEqual(
                        abs(F(d["displacement"][i][j]) - delta[j]), position
                    )
                    self.assertLessEqual(
                        abs(F(d["velocity"][i][j]) - speed[j]), velocity
                    )
        if frame == 16:
            center = xs.index(F(1, 2))
            missing = xs.index(F(1, 8))
            self.assertGreater(d["velocity"][center][2], 0)
            self.assertEqual(d["velocity"][missing][2], 0)
            self.assertGreater(d["velocity_error"][missing], 0)

    def test_record_and_rehashed_trace(self):
        data = json.loads(self.json.read_bytes())
        data["active"]["frames"][-1]["a"] = [0, 0]
        self.json.write_text(mixed.encode(data), encoding="ascii")
        with self.assertRaises(ValueError):
            mixed_grid.export(self.base, self.target)
        data = json.loads(mixed.encode(self.data))
        rows = self.trace.splitlines(keepends=True)
        rows[0] = b"[]\n"
        data["active"]["digest"] = hashlib.sha256(b"".join(rows[:32])).hexdigest()
        self.json.write_text(mixed.encode(data), encoding="ascii")
        self.panels.write_bytes(b"".join(rows))
        with self.assertRaises(ValueError):
            mixed_grid.export(self.base, self.target)
        self.assertFalse(self.target.exists())

    def test_inputs(self):
        for options in ({"frame": 17}, {"frame": -1}, {"cells": 0}, {"cells": False}):
            with self.assertRaises(ValueError):
                mixed_grid.export(self.base, self.target, **options)
        with self.assertRaises(ValueError):
            mixed_grid.export(self.base, self.json)
