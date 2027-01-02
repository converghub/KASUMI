"""Sample the active lake as an ASCII VTK structured grid.

Recompute the full record before exporting. Pointwise bounds include the
time intervals, the omitted profile tail and rounding to binary64. They
do not cover interpolation between nodes. The heat accounts are global.
"""

import argparse
import io
import json
from fractions import Fraction as Q
from math import inf, isqrt, nextafter
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import NamedTuple

from . import mixed
from .ribbon import ribbon_error, ribbon_value
from .sweep_box import BITS, ONE, Box


def _replay(base):
    raw = (base / "mixed.json").read_bytes()
    saved = json.loads(raw)
    panels = (base / "panels.jsonl").read_bytes()
    if len(panels.splitlines()) != 2 * saved["steps"]:
        raise ValueError("時間区間の記録が不足しています")
    trace = io.BytesIO()
    data = mixed.run(
        saved["steps"], saved["modes"], Q(saved["mach"]), Q(saved["time"]), trace=trace
    )
    if mixed.encode(data).encode("ascii") != raw or trace.getvalue() != panels:
        raise ValueError("区間計算の再現結果が記録と一致しません")
    return data


def _sample(box):
    """Return the printed double and a double upper bound for its radius."""
    value = box.mid / ONE
    ticks = Q.from_float(value) * ONE
    radius = max(ticks - box.lo, box.hi - ticks) / ONE
    bound = float(radius)
    if bound < radius:
        bound = nextafter(bound, inf)
    return value, bound


class _Column(NamedTuple):
    x: float
    sphere_x2: Q
    displacement: tuple
    velocity: tuple
    radius: float
    speed_radius: float
    ys: list
    zs: list


def _column(x, row, modes, axis):
    a, b, h, u, v, c = (Box(*row[name]) for name in mixed.KEYS[:6])
    error = ribbon_error(modes).hi
    phi = ribbon_value(x, modes) + Box(-error, error)
    shape = Box.of(1 + x * x)
    dy, dz = a + b * shape, h * phi
    sy, ry = _sample(dy)
    sz, rz = _sample(dz)
    vy, ey = _sample(u + v * shape)
    vz, ez = _sample(c * phi)
    sx, rx = _sample(Box.of(x))
    return _Column(
        sx,
        (x + Q(1, 2)) ** 2,
        (0, sy, sz),
        (0, vy, vz),
        max(rx, ry, rz),
        max(ey, ez),
        [_sample(t + dy) for t in axis],
        [_sample(t + dz) for t in axis],
    )


def _write(stream, data, frame, cells):
    modes = data["modes"]
    line = [Q(2 * i, cells) - 1 for i in range(cells + 1)]
    # Include centers and points of maximum slope for every displayed
    # strip with amplitude at least one 112-bit tick.
    markers = {
        Q(j, 16 << (n + 1))
        for n in range(min(modes, isqrt(BITS + 1)))
        for j in (13, 16, 19)
    }
    xs = sorted(set(line) | markers)
    axis = [Box.of(t) for t in line]
    row = data["active"]["frames"][frame]
    columns = [_column(x, row, modes, axis) for x in xs]

    # The two nontrivial coordinates separate, so storage grows with
    # cross-section area. Stream each VTK array in X-fastest order.
    def slices():
        for k, z in enumerate(line):
            for j, y in enumerate(line):
                yield j, k, y, z

    count = len(xs) * len(line) ** 2
    time = Q(data["time"]) * frame / 16
    stream.write(
        f"# vtk DataFile Version 4.2\nKASUMI mixed Mach {data['mach']} t={time} nodal bounds\nASCII\nDATASET STRUCTURED_GRID\nDIMENSIONS {len(xs)} {len(line)} {len(line)}\nPOINTS {count} double\n"
    )
    for j, k, _, _ in slices():
        stream.writelines(f"{col.x} {col.ys[j][0]} {col.zs[k][0]}\n" for col in columns)
    stream.write(f"POINT_DATA {count}\nVECTORS label double\n")
    for _, _, y, z in slices():
        yz = f"{float(y)} {float(z)}"
        stream.writelines(f"{col.x} {yz}\n" for col in columns)
    for field in ("displacement", "velocity"):
        stream.write(f"VECTORS {field} double\n")
        values = "".join(
            f"{x} {y} {z}\n" for x, y, z in (getattr(col, field) for col in columns)
        )
        for _ in slices():
            stream.write(values)
    stream.write("SCALARS phase int 1\nLOOKUP_TABLE default\n")
    for _, _, y, z in slices():
        remaining = Q(1, 16) - (y + Q(1, 2)) ** 2 - z * z
        fluid = "1\n" if y <= 0 else "0\n"
        stream.writelines(
            "2\n" if col.sphere_x2 <= remaining else fluid for col in columns
        )
    stream.write("SCALARS position_error double 1\nLOOKUP_TABLE default\n")
    for j, k, _, _ in slices():
        stream.writelines(
            f"{max(col.radius, col.ys[j][1], col.zs[k][1])}\n" for col in columns
        )
    stream.write("SCALARS velocity_error double 1\nLOOKUP_TABLE default\n")
    values = "".join(f"{col.speed_radius}\n" for col in columns)
    for _ in slices():
        stream.write(values)
    return len(xs), len(line), len(line)


def export(base: Path, out: Path, frame=16, cells=32):
    """Export active frame 0–16 after a byte-for-byte replay of both runs."""
    if type(frame) is not int or not 0 <= frame <= 16:
        raise ValueError("フレームは0から16までの整数です")
    if type(cells) is not int or cells < 1:
        raise ValueError("分割数には正整数を指定してください")
    if out.suffix.lower() != ".vtk":
        raise ValueError("保存先には .vtk を指定してください")
    data = _replay(base)
    out.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=out.parent) as tmp:
        stage = Path(tmp) / "grid.vtk"
        with stage.open("w", encoding="ascii", newline="\n") as stream:
            dims = _write(stream, data, frame, cells)
        stage.replace(out)
    return dims


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory", type=Path)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--frame", type=int, default=16)
    p.add_argument(
        "--cells",
        type=int,
        default=32,
        help="uniform cells per axis before adding strip samples",
    )
    args = p.parse_args()
    dims = export(args.directory, args.out, args.frame, args.cells)
    print(f"{args.out}  {dims[0]} × {dims[1]} × {dims[2]} material points")


if __name__ == "__main__":
    main()
