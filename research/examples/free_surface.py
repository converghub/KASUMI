"""Exact samples of Benchmark.box at t = 1/2, exported for a VTK reader.

The points are the reconstruction, not the exact interface. The nonlinear
ramp is sampled at multiples of 1/8. The display grid inserts the midpoints.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from pathlib import Path

WIDTH = Q(1, 8)
TIME = Q(1, 2)
DIMS = (17, 33, 17)


def ramp(y):
    return max(y, 0) ** 2


def sample(x, y, z):
    """Return material, interpolated fields and discrepancies, in material coordinates."""
    a = min(y // WIDTH, 7) * WIDTH
    u = a + WIDTH
    if not -1 <= a <= y <= u <= 1:
        raise ValueError("outside the transverse grid")
    value = ((u - y) * ramp(a) + (y - a) * ramp(u)) / WIDTH
    dv = abs(value - ramp(y))
    if dv > WIDTH ** 2 / 4:
        raise ArithmeticError("Grid.cell_bound failed")
    sphere = (x + Q(1, 2)) ** 2 + (y + Q(1, 2)) ** 2 + z ** 2 - Q(1, 16)
    phase = 2 if sphere <= 0 else 1 if x <= 0 else 0
    velocity = (x + value, y, z)
    position = tuple(r + TIME * v for r, v in zip((x, y, z), velocity, strict=True))
    return position, velocity, (x, y, z), phase, sphere, TIME * dv, dv


def nodes():
    """The first material coordinate varies fastest in a structured grid."""
    for k in range(DIMS[2]):
        for j in range(DIMS[1]):
            for i in range(DIMS[0]):
                yield sample(Q(i - 8, 8), Q(j - 16, 16), Q(k - 8, 8))


def exact(value):
    number = float(value)
    if Q(number) != value:
        raise ArithmeticError(f"non-dyadic sample {value}")
    return str(number)


def vtk():
    rows = list(nodes())
    lines = ["# vtk DataFile Version 4.2", "KASUMI material reconstruction t=0.5 h=0.125",
             "ASCII", "DATASET STRUCTURED_GRID", "DIMENSIONS " + " ".join(map(str, DIMS)),
             f"POINTS {len(rows)} double"]
    for col, name in enumerate(("position", "velocity", "reference")):
        if col:
            lines.append(f"VECTORS {name} double")
        lines.extend(" ".join(map(exact, row[col])) for row in rows)
        if col == 0:
            lines.append(f"POINT_DATA {len(rows)}")
    for col, name in enumerate(("phase", "sphere_level", "position_error", "velocity_error"), 3):
        lines.extend([f"SCALARS {name} double 1", "LOOKUP_TABLE default"])
        lines.extend(exact(row[col]) for row in rows)
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("target", type=Path)
    target = parser.parse_args().target
    target.write_text(vtk(), encoding="ascii")
    print(target, "17 x 33 x 17 points, maximum errors (position, velocity) =",
          *map(max, list(zip(*nodes(), strict=True))[-2:]))
