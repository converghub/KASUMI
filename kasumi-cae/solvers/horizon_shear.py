"""三相立方体の二重せん断を節点から線形補間し、位置と速度の誤差を評価します。

rate と time は整数・小数・分数で指定し、約分後の分子・分母は各64桁以内です。
"""

import argparse
import json
import sys
from fractions import Fraction as Q
from itertools import chain, pairwise
from pathlib import Path
from xml.etree import ElementTree as ET

from .cubic_flux import rational
from .horizon import _array

_X = (Q(-1), Q(-3, 4), Q(-1, 4), Q(0), Q(1))


def _profile(cells):
    """Sample only knots. Both transverse axes use this same chord table."""
    knots = [Q(2 * i, cells) - 1 for i in range(cells + 1)]
    values = [(s, max(s, Q(0)) ** 2) for s in knots]
    axis = []
    for (a, u), (b, v) in pairwise(values):
        axis.extend(((a, u), ((a + b) / 2, (u + v) / 2)))
    axis.append(values[-1])
    return axis


def _particle(c, t, x, y_row, z_row):
    y, gy = y_row
    z, gz = z_row
    velocity = c * x + gy, c * y + gz, c * z
    position = x + t * velocity[0], y + t * velocity[1], z + t * velocity[2]
    return velocity, position


def analyze(rate: str, time: str, cells: int, *, vtk: Path | None = None):
    """Specialize Horizon.Shear.pointwise_bound to equal width cells."""
    c, t = rational(rate), rational(time)
    dilation = 1 + c * t
    if t < 0 or dilation <= 0:
        raise ValueError("time ≥ 0 かつ 1 + rate × time > 0 の範囲で指定してください。")
    if type(cells) is not int or cells not in (8, 16, 24, 32):
        raise ValueError("cells は 8〜32 の範囲で 8 の倍数にしてください。")

    axis = _profile(cells)
    width = axis[2][0] - axis[0][0]
    radius = width**2 / 4
    middle = axis[cells + 1]  # midpoint of the first nonnegative interval
    v, p = _particle(c, t, Q(0), middle, middle)
    ratio = dilation**3
    report = {
        "input": {"rate": str(c), "time": str(t), "cells": cells},
        "cell_width": str(width),
        "dilation": str(dilation),
        "volume_ratio": str(ratio),
        "velocity_error_bound": str(radius),
        "position_error_bound": str(t * radius),
        "sample": {
            "reference_position": ["0", str(middle[0]), str(middle[0])],
            "velocity": list(map(str, v)),
            "position": list(map(str, p)),
        },
        "scope": "物質座標上の実数値の線形再構成に対する最大成分誤差。VTU の浮動小数点丸めは保証範囲外です。",
    }
    if vtk is not None:
        if vtk.suffix.lower() != ".vtu":
            raise ValueError("出力先は拡張子 .vtu の新規ファイルを指定してください。")
        data = _snapshot(c, t, axis, ratio)
        with vtk.open("xb") as stream:
            stream.write(data)
        report["vtk"] = str(vtk)
    return report


def _snapshot(c, t, axis, ratio):
    nx = len(_X)
    plane = nx * len(axis)
    try:
        volume = float(ratio)
    except OverflowError as exc:
        raise ValueError("体積倍率が Float64 の範囲を超えます。") from exc
    if float(ratio * (_X[1] - _X[0]) * (axis[1][0] - axis[0][0]) ** 2) == 0:
        raise ValueError("最小セルの体積が Float64 でゼロになります。")

    points, labels, velocities, connectivity, phases = [], [], [], [], []
    for k, z in enumerate(axis):
        for j, y in enumerate(axis):
            for i, x in enumerate(_X):
                v, p = _particle(c, t, x, y, z)
                point = tuple(map(float, p))
                # The triangular map has z = Z(z), y = Y(y,z), x = X(x,y).
                # Check every rounded diagonal edge before writing the mesh.
                if (
                    (i and point[0] <= points[-1][0])
                    or (j and point[1] <= points[-nx][1])
                    or (k and point[2] <= points[-plane][2])
                ):
                    raise ValueError("Float64 では体積セルが潰れます。")
                labels.append((float(x), float(y[0]), float(z[0])))
                velocities.append(tuple(map(float, v)))
                points.append(point)
                if i and j and k:
                    first = len(points) - 2 - nx - plane
                    for base in (first, first + plane):
                        connectivity.extend((base, base + 1, base + 1 + nx, base + nx))
                    # Upper corner classifies the cell interior on this fitted grid.
                    solid = all(_X[1] < a <= _X[2] for a in (x, y[0], z[0]))
                    phases.append(2 if solid else int(x <= 0))

    root = ET.Element(
        "VTKFile", type="UnstructuredGrid", version="1.0", byte_order="LittleEndian"
    )
    piece = ET.SubElement(
        ET.SubElement(root, "UnstructuredGrid"),
        "Piece",
        NumberOfPoints=str(len(points)),
        NumberOfCells=str(len(phases)),
    )

    def vectors(parent, name, rows):
        _array(parent, name, chain.from_iterable(rows), components=3)

    vectors(ET.SubElement(piece, "Points"), "position", points)
    cells = ET.SubElement(piece, "Cells")
    _array(cells, "connectivity", connectivity, "Int32")
    _array(cells, "offsets", range(8, len(connectivity) + 1, 8), "Int32")
    _array(cells, "types", [12] * len(phases), "UInt8")
    fields = ET.SubElement(piece, "PointData", Vectors="velocity")
    vectors(fields, "reference_position", labels)
    vectors(fields, "velocity", velocities)
    materials = ET.SubElement(piece, "CellData", Scalars="phase")
    _array(materials, "phase", phases, "UInt8")
    _array(materials, "reference_density", (p + 1 for p in phases))
    _array(materials, "volume_ratio", [volume] * len(phases))
    ET.indent(root)
    return ET.tostring(root, encoding="utf-8", xml_declaration=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rate", required=True, help="膨張率 c")
    parser.add_argument("--time", required=True, help="評価時刻")
    parser.add_argument(
        "--cells", required=True, type=int, help="y, z 各方向の補間区間数"
    )
    parser.add_argument("--vtk", type=Path, help="再構成格子を新規 .vtu に保存")
    # argparse treats a separate negative fraction such as -1/2 as an option.
    argv = []
    for token in sys.argv[1:]:
        if (
            argv[-1:] == ["--rate"]
            and token.startswith("-")
            and not token.startswith("--")
        ):
            argv[-1] += "=" + token
        else:
            argv.append(token)
    args = parser.parse_args(argv)
    try:
        result = analyze(args.rate, args.time, args.cells, vtk=args.vtk)
    except (ValueError, OSError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, ensure_ascii=False, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
