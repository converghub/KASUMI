"""Closed water/air tank with KASUMI Transport's three-dimensional MAC model."""

from __future__ import annotations

import itertools
import math
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

_GRID = (32, 48, 64, 96, 128, 192)
_SUBSTEPS = (1, 2, 4, 8, 16)
_BINARY = Path(__file__).resolve().parents[1] / "build" / "water" / "solver"

# The staging arrays in water.hpp use this field order.
_FIELDS = [
    ["liquid", "液体体積率", "1"],
    ["pressure", "ゲージ圧", "Pa"],
    ["hydrostatic", "局所静水圧", "Pa"],
    ["nonhydrostatic", "非静水圧", "Pa"],
    ["dynamic", "動圧 ½ρ|u|²", "Pa"],
    ["speed", "速さ", "m/s"],
    ["ux", "速度 x", "m/s"],
    ["uy", "速度 y", "m/s"],
    ["uz", "速度 z", "m/s"],
]
SPEC = {
    "id": "water",
    "title": "自由水面と漂流体",
    "subtitle": "三次元・気液・回転楕円体",
    "description": "水柱の崩壊や定在波を追い、局所の水位と圧力、右壁に働く力、漂流体の位置を測ります。",
    "parameters": [
        [
            "mode",
            "初期状態",
            "",
            "column",
            {
                "column": "正方形の水柱",
                "gate": "全幅のダム",
                "cylinder": "隅の四分円柱",
                "still": "静水",
                "wave": "一次定在波",
            },
            None,
            None,
            "水槽",
        ],
        ["length", "長さと幅（高さは 1/4）", "m", 4.0, 0.1, 100.0, 0.0001, "水槽"],
        ["depth", "初期水深・波の平均水深", "m", 0.25, 0.0, 25.0, 0.00001, "水槽"],
        ["rise", "水柱の上乗せ高さ・波の振幅", "m", 0.5, 0.0, 25.0, 0.00001, "水槽"],
        ["width", "水柱の辺・貯水長・円柱半径", "m", 1.0, 0.0, 100.0, 0.00001, "水槽"],
        ["x0", "正方形の起点 x", "m", 0.2, 0.0, 100.0, 0.001, "水槽"],
        ["z0", "正方形の起点 z", "m", 1.5, 0.0, 100.0, 0.001, "水槽"],
        ["rho", "液体の密度", "kg/m³", 1000.0, 200.0, 3000.0, 0.1, "気液"],
        ["gas", "気体の密度", "kg/m³", 1.2, 0.01, 150.0, 0.01, "気液"],
        ["nu", "共通の動粘度", "m²/s", 0.000001, 0.0, 0.01, 0.0000001, "気液"],
        ["px", "プローブ x", "m", 2.8, 0.0, 100.0, 0.0001, "計測点"],
        ["py", "底からの高さ y", "m", 0.1, 0.0, 25.0, 0.0001, "計測点"],
        ["pz", "プローブ z", "m", 2.0, 0.0, 100.0, 0.0001, "計測点"],
        ["count", "個数（0 で無効）", "", 2, 0, 8, 1, "漂流体"],
        ["bx", "初期重心 x", "m", 1.36, 0.0, 100.0, 0.001, "漂流体"],
        ["by", "初期重心 y", "m", 0.23, 0.0, 25.0, 0.001, "漂流体"],
        ["bz", "第 1 物体の重心 z", "m", 1.75, 0.0, 100.0, 0.001, "漂流体"],
        ["gap", "重心間隔（+z 方向）", "m", 0.5, 0.0, 100.0, 0.001, "漂流体"],
        ["a", "赤道半径", "m", 0.048, 0.0001, 10.0, 0.0001, "漂流体"],
        ["b", "極半径（初期軸は y）", "m", 0.04, 0.0001, 10.0, 0.0001, "漂流体"],
        ["sg", "物体と液体の密度比", "", 0.75, 0.05, 10.0, 0.01, "漂流体"],
        ["mesh", "水平分割 1〜6（32, 48, 64, 96, 128, 192）", "", 4, 1, 6, 1, "計算"],
        ["duration", "終了時刻", "s", 2.4, 0.0001, 100.0, 0.0001, "計算"],
        ["dt", "出力時間間隔の上限", "s", 0.004, 0.00001, 0.05, 0.00001, "計算"],
        ["substeps", "出力間の最小分割数（1, 2, 4, 8, 16）", "", 1, 1, _SUBSTEPS[-1], 1, "計算"],
        ["cycles", "多重格子サイクル数", "", 8, 2, 32, 1, "計算"],
        ["frames", "動画枚数（0 で無効）", "", 10, 0, 16, 1, "計算"],
    ],
    "presets": [
        {"name": "水柱崩壊と 2 個の漂流体", "values": {"mode": "column", "count": 2}},
        {
            "name": "静水圧と右壁荷重",
            "values": {
                "mode": "still",
                "count": 0,
                "depth": 0.5,
                "px": 4.0,
                "py": 0.0,
                "duration": 0.04,
                "frames": 0,
            },
        },
        {
            "name": "密閉槽の一次定在波",
            "values": {
                "mode": "wave",
                "count": 0,
                "depth": 0.5,
                "rise": 0.02,
                "nu": 0.0,
                "px": 0.0,
                "py": 0.0,
                "duration": 4.2,
                "dt": 0.01,
            },
        },
        {
            "name": "乾床ダム崩壊・Martin と Moyce",
            "values": {
                "mode": "gate",
                "count": 0,
                "length": 0.4572,
                "depth": 0.0,
                "rise": 0.05715,
                "width": 0.05715,
                "px": 0.15,
                "py": 0.006,
                "pz": 0.2286,
                "duration": 0.3,
                "dt": 0.001,
            },
        },
        {
            "name": "円柱の放射状崩壊・Martin と Moyce",
            "values": {
                "mode": "cylinder",
                "count": 0,
                "length": 0.4572,
                "depth": 0.0,
                "rise": 0.05715,
                "width": 0.05715,
                "px": 0.1,
                "py": 0.003,
                "pz": 0.1,
                "duration": 0.3,
                "dt": 0.001,
                "mesh": 6,
            },
        },
    ],
    "refine": "mesh",
    "primary": "wall_peak",
    "default_field": "liquid",
}
_DEFAULTS = {row[0]: row[3] for row in SPEC["parameters"]}
for _preset in SPEC["presets"]:
    _preset["values"] = _DEFAULTS | _preset["values"]

# Selected mean dimensionless arrival times, Martin & Moyce (1952)
# Part IV, Tables 1 and 5, n²=1, a=2¼ inches. The paper fixes T(1.44)=0.80.
_MM = {
    "gate": ((1.44, 1.89, 2.56, 3.0, 3.89, 4.78), (0.80, 1.14, 1.62, 1.93, 2.54, 3.21)),
    # At Z=3 the last replicate is 2.09. The printed mean of 2.02, 2.02,
    # and 2.09 is 2.04 (p. 319, Table 5).
    "cylinder": (
        (1.44, 1.89, 2.56, 3.0, 3.89, 4.11),
        (0.80, 1.17, 1.70, 2.04, 2.77, 2.97),
    ),
}


def _controls(p, audit=False):
    """Validate dependent geometry before allocating any GPU buffers."""
    p = dict(p)
    for key, name, _, default, lo, hi, *_ in SPEC["parameters"]:
        value = p.get(key, default)
        if isinstance(lo, dict):
            if not isinstance(value, str) or value not in lo:
                raise ValueError(f"{name}を選び直してください。")
        else:
            if (
                type(value) not in (int, float)
                or not lo <= value <= hi
                or (type(default) is int and int(value) != value)
            ):
                raise ValueError(f"{name} は {lo} から {hi} の範囲で指定してください。")
            value = type(default)(value)
        p[key] = value
    n, mode, length = _GRID[p["mesh"] - 1], p["mode"], p["length"]
    h, height, d = length / n, length / 4, p["depth"]
    rise = p["rise"] if mode != "still" else 0.0
    width = p["width"] if mode in ("gate", "column", "cylinder") else 0.0
    x0, z0 = (p["x0"], p["z0"]) if mode == "column" else (0.0, 0.0)
    if d + rise > height or d + rise < h:
        raise ValueError(
            f"水深と上乗せ高さの合計は 1 セル（{h:g} m）以上、水槽高さ {height:g} m 以下にしてください。"
        )
    if mode != "still" and rise <= 0:
        raise ValueError("静水以外では水柱高さまたは波の振幅を正にしてください。")
    if mode == "wave" and not (rise < d and rise + d < height):
        raise ValueError("定在波の山と谷が底や上蓋に触れない振幅にしてください。")
    if mode in ("column", "gate", "cylinder") and (
        width < h or x0 + width > length or z0 + width > length
    ):
        raise ValueError(
            "水柱の幅は 1 セル以上にし、起点と幅が水槽に収まるようにしてください。"
        )
    if p["px"] > length or p["py"] > height or p["pz"] > length:
        raise ValueError(
            f"プローブは x,z が 0〜{length:g} m、y が 0〜{height:g} m の位置に置いてください。"
        )
    if not 1.0e-4 <= p["gas"] / p["rho"] <= 0.95:
        raise ValueError("気液密度比を 0.0001〜0.95 にしてください。")
    count, a, b, sg = p["count"], p["a"], p["b"], p["sg"]
    bx, by, bz, gap = (p[k] for k in ("bx", "by", "bz", "gap")) if count else (0.0,) * 4
    if count:
        if not 0.6 * a <= b <= 1.5 * a:
            raise ValueError("極半径を赤道半径の 0.6〜1.5 倍にしてください。")
        if count == 1:
            gap = 0.0
        if (
            not a <= bx <= length - a
            or not b <= by <= height - b
            or not a <= bz <= length - a - (count - 1) * gap
            or count > 1
            and gap < 2 * a
        ):
            raise ValueError(
                "漂流体を水槽の内側に収めてください。複数なら重心間隔を赤道直径以上にしてください。"
            )
        mass = (4 * math.pi / 3) * a * a * b * sg / (h**3)
        if not 0.001 <= mass < 700:
            raise ValueError(
                "物体質量が液体 1 セル質量の 0.001〜700 倍に収まるように半径か格子を変更してください。"
            )
    if audit and n != 32:
        raise ValueError("検算用の行列出力は水平 32 分割に限ります。")
    if p["substeps"] not in _SUBSTEPS:
        raise ValueError("出力間の最小分割数は 1, 2, 4, 8, 16 から選んでください。")
    steps = max(2, math.ceil(p["duration"] / p["dt"]))
    if steps > 1600:
        raise ValueError(
            "出力区間は 1600 までです。終了時刻を短くするか出力時間間隔を増やしてください。"
        )
    interval = p["duration"] / steps
    if interval * p["nu"] / (h * h) > 1 / 6:
        raise ValueError(
            "粘性の陽的な更新が不安定になります。出力時間間隔か動粘度を下げてください。"
        )
    if p["frames"] == 1:
        raise ValueError("動画枚数は 0 または 2〜16 にしてください。")
    frames, stride = min(steps, p["frames"]), 1
    # Reserve space for time series and trajectories, even for eight bodies.
    while len(_FIELDS) * n**3 * (1 + frames / stride**3) > 84_000_000:
        stride *= 2
    args = [
        mode,
        n,
        length,
        p["rho"],
        p["gas"],
        p["nu"],
        d,
        rise,
        width,
        x0,
        z0,
        p["px"],
        p["py"],
        p["pz"],
        count,
        bx,
        by,
        bz,
        gap,
        a,
        b,
        sg,
        p["duration"],
        steps,
        p["cycles"],
        frames,
        stride,
        int(audit),
    ]
    if p["substeps"] != 1:
        args.append(p["substeps"])
    area = {
        "gate": width * length,
        "column": width**2,
        "cylinder": math.pi * width**2 / 4,
    }.get(mode, 0.0)
    volume = d * length**2 + rise * area
    return p, list(map(str, args)), n, steps, frames, stride, volume


def validate(p):
    return _controls(p)[0]


def _execute(args, work, progress):
    if not (_BINARY.is_file() and _BINARY.with_name("transport.metallib").is_file()):
        raise RuntimeError(
            "水槽ソルバーが未構築です。docs/water.md の手順で Metal 版をビルドしてください。"
        )
    with subprocess.Popen(
        [str(_BINARY), *args],
        cwd=work,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    ) as child:
        errors = []
        try:
            for line in child.stdout:
                pair = line.split()
                if (
                    len(pair) == 2
                    and all(s.isdigit() for s in pair)
                    and int(pair[1]) > 0
                ):
                    progress(
                        0.02 + 0.84 * int(pair[0]) / int(pair[1]),
                        f"気液と力積交換 {pair[0]} / {pair[1]}",
                    )
                else:
                    errors.append(line.strip())
        except BaseException:
            child.kill()
            raise
        if child.wait():
            reason = " ".join(errors)[-400:]
            raise RuntimeError(
                f"水槽の計算が停止しました。時間間隔、格子、物体配置を確認してください。{reason}"
            )


def _table(work, name, rows):
    import numpy as np

    values = np.genfromtxt(work / name, names=True, delimiter=",", ndmin=1)
    if len(values) != rows or not all(
        np.isfinite(values[k]).all() for k in values.dtype.names
    ):
        raise RuntimeError(f"計測ファイル {name} の行数または数値が不正です。")
    return values


def _fields(work, folder, name, target, n, h):
    import numpy as np

    data = np.fromfile(work / name, dtype=np.float32)
    if data.size != len(_FIELDS) * n**3 // 4 or not np.isfinite(data).all():
        raise RuntimeError(f"水槽の出力場 {name} が不完全です。")
    values = data.reshape(len(_FIELDS), n, n // 4, n)
    x = h * (np.arange(n) + 0.5)
    np.savez(
        folder / target,
        x=x,
        y=x[: n // 4],
        z=x,
        **{key: f for (key, *_), f in zip(_FIELDS, values)},
    )
    (work / name).unlink()
    if target == "fields.npz":
        _surfaces(folder, values, n, h)


def _vtk(path, points, cells, cell_type, association, attributes):
    """Legacy VTK unstructured mesh. Coordinates and attributes use SI units."""
    import numpy as np

    with path.open("w", encoding="ascii") as f:
        f.write(
            "# vtk DataFile Version 3.0\nKASUMI Water SI\nASCII\nDATASET UNSTRUCTURED_GRID\n"
        )
        f.write(f"POINTS {len(points)} double\n")
        np.savetxt(f, points, fmt="%.17g")
        f.write(f"CELLS {len(cells)} {cells.size + len(cells)}\n")
        np.savetxt(
            f, np.column_stack([np.full(len(cells), cells.shape[1]), cells]), fmt="%d"
        )
        f.write(f"CELL_TYPES {len(cells)}\n")
        f.write(f"{cell_type}\n" * len(cells))
        f.write(
            f"{association}_DATA {len(points) if association == 'POINT' else len(cells)}\n"
        )
        for key, value in attributes.items():
            if value.ndim == 1:
                f.write(f"SCALARS {key} double 1\nLOOKUP_TABLE default\n")
            else:
                f.write(f"VECTORS {key} double\n")
            np.savetxt(f, value, fmt="%.17g")


def _surfaces(folder, values, n, h):
    """Equivalent liquid height and complete wall faces for pressure integration."""
    import numpy as np

    m = n // 4
    z, x = np.indices((n, n))
    level = h * values[0].sum(axis=1, dtype=float).ravel()
    points = np.column_stack([h * (x.ravel() + 0.5), level, h * (z.ravel() + 0.5)])
    first = np.arange(n * n).reshape(n, n)[:-1, :-1].reshape(-1, 1)
    _vtk(
        folder / "surface.vtk",
        points,
        first + [0, n, n + 1, 1],
        9,
        "POINT",
        {"depth_m": level},
    )
    z, y = np.indices((n + 1, m + 1))
    points = np.column_stack([np.full(z.size, n * h), h * y.ravel(), h * z.ravel()])
    first = np.arange(z.size).reshape(n + 1, m + 1)[:-1, :-1].reshape(-1, 1)
    _vtk(
        folder / "wall.vtk",
        points,
        first + [0, 1, m + 2, m + 1],
        9,
        "CELL",
        {
            key: values[i, :, :, -1].ravel()
            for i, key in enumerate(
                ["liquid", "pressure_Pa", "hydrostatic_Pa", "nonhydrostatic_Pa"]
            )
        },
    )


def _tracks(folder, bodies, count):
    import numpy as np

    def columns(*keys):
        return np.column_stack([bodies[key] for key in keys])

    first = np.arange(len(bodies) - count).reshape(-1, 1)
    _vtk(
        folder / "tracks.vtk",
        columns("x_m", "y_m", "z_m"),
        first + [0, count],
        3,
        "POINT",
        {
            "body": bodies["body"],
            "time_s": bodies["time_s"],
            "velocity_mps": columns("ux_mps", "uy_mps", "uz_mps"),
            "axis": columns("nx", "ny", "nz"),
        },
    )


def _curve(title, x, y, a, b):
    return {
        "title": title,
        "x": x,
        "y": y,
        "data": [[float(i), float(j)] for i, j in zip(a, b)],
    }


def _sampled_peak_error(values, errors):
    """Bound changes to a recorded maximum while each predictor is frozen."""
    top = float(max(values))
    high = max(
        math.nextafter(float(v) + float(e), math.inf) for v, e in zip(values, errors)
    )
    low = max(
        math.nextafter(float(v) - float(e), -math.inf) for v, e in zip(values, errors)
    )
    return min(float(max(errors)), math.nextafter(max(top - low, high - top), math.inf))


def _pressure_centre(
    bed_to_lid, h, gravity, liquid, gas, force, moment, force_error, moment_error
):
    """Enclose M/F with a *common* vertical liquid arrangement in F and M.

    Freeze the recorded mixed-density integrals. Treat the two pressure
    projection errors as an independent box and use exact rational arithmetic
    on the stored inputs. No result is reported if zero force is admissible.
    """
    from fractions import Fraction as Q

    h, gravity, liquid, gas, force, moment, ef, em = map(
        Q, (h, gravity, liquid, gas, force, moment, force_error, moment_error)
    )
    k = (liquid - gas) * gravity * h**3
    half = Q(1, 2)
    # Only the layer containing the trial height needs individual cells.
    # Elsewhere the nearest interval is flush with a cell edge.
    layers, weights, skew = {}, {}, Q(0)
    for j, row in enumerate(bed_to_lid):
        active = [Q(float(a)) for a in row if 0 < a < 1]
        if active:
            layers[j] = active
            weights[j] = sum(a * (1 - a) / 2 for a in active)
            skew += sum(a * (1 - a) * (2 * a - 1) / 12 for a in active)
    swing = k * sum(weights.values())
    minimum = abs(force) - swing - ef
    if minimum <= 0:
        return None
    sign = 1 if force > 0 else -1
    limit = (abs(moment) + em + h * len(bed_to_lid) * swing) / (minimum * h)

    def edge(side):
        # Solve for the zero of the extremal signed moment about h*u.
        # Both envelopes decrease strictly because |F| >= minimum.
        nearest = side * sign < 0
        lo, hi = -limit, limit
        for _ in range(54):
            u = (lo + hi) / 2
            spread = sum(w * abs(j + half - u) for j, w in weights.items())
            spread += skew if nearest else -skew
            j = u // 1
            if j in layers:
                d = abs(j + half - u)
                for alpha in layers[j]:
                    a = alpha if nearest else 1 - alpha
                    spread += a * max(0, (1 - a) / 2 - d) ** 2 / 2
            value = sign * (moment - h * u * force) + side * (
                em + h * abs(u) * ef + k * h * spread
            )
            if value > 0:
                lo = u
            else:
                hi = u
        return math.nextafter(float(h * (lo if side < 0 else hi)), side * math.inf)

    return edge(-1), edge(1)


def _period(p):
    k = math.pi / p["length"]
    d, r = p["depth"], p["gas"] / p["rho"]
    inertia = 1 / math.tanh(k * d) + r / math.tanh(k * (p["length"] / 4 - d))
    return 2 * math.pi / math.sqrt(9.81 * k * (1 - r) / inertia)


def _wave(t, mode, p):
    import numpy as np

    period = _period(p)
    crossings = np.flatnonzero((mode[1:] >= 0) != (mode[:-1] >= 0))

    def zero(j):
        # Recover t(mode=0) using a local inverse cubic for a resolved
        # monotone crossing. Always stay inside the observed sign bracket.
        if 0 < j < len(mode) - 2:
            values = mode[j - 1 : j + 3]
            v = values / np.max(abs(values))
            slope = np.diff(v)
            if np.all(slope > 1.0e-6) or np.all(slope < -1.0e-6):
                estimate = t[j] + sum(
                    (t[j - 1 + i] - t[j])
                    * math.prod(v[k] / (v[k] - v[i]) for k in range(4) if k != i)
                    for i in range(4)
                )
                if t[j] <= estimate <= t[j + 1]:
                    return estimate
        return t[j] - mode[j] * (t[j + 1] - t[j]) / (mode[j + 1] - mode[j])

    times = [zero(j) for j in crossings]
    omega = 2 * math.pi / period
    rms = np.sqrt(np.mean((mode / p["rise"] - np.cos(omega * t)) ** 2))
    return (
        period,
        2 * float(times[1] - times[0]) if len(times) >= 2 else None,
        float(rms),
    )


def _arrival_samples(t, front, width, targets):
    """First upward crossing and the two recorded times bracketing it."""
    import numpy as np

    times, brackets = [], []
    for z in targets:
        target = z * width
        found = np.flatnonzero((front[:-1] < target) & (front[1:] >= target))
        if not len(found):
            break
        j = found[0]
        time = t[j] + (target - front[j]) * (t[j + 1] - t[j]) / (
            front[j + 1] - front[j]
        )
        times.append(float(time * math.sqrt(9.81 / width)))
        brackets.append((float(t[j]), float(t[j + 1])))
    return times, brackets


def _arrival(t, front, width, targets):
    """Do not clamp unobserved targets to the last sample."""
    return _arrival_samples(t, front, width, targets)[0]


def _timing_range(brackets, width, reference):
    """Enclose the aligned RMS (%) over all choices inside the same brackets.

    One common alignment time is used for all observations, including in
    the lower bound. Recorded seconds are binary64, dimensions and printed
    times are decimal. Only the square roots need outward enclosure.
    """
    from fractions import Fraction

    def sqrt_box(q):
        scale = 1 << 100
        k = math.isqrt(q.numerator * scale * scale // q.denominator)
        return Fraction(k, scale), Fraction(k + 1, scale)

    if len(brackets) != len(reference) or len(reference) < 2:
        raise ValueError("到達時刻の比較には基準点を含む全観測区間が必要です。")
    lo, hi = sqrt_box(Fraction("9.81") / Fraction(str(width)))
    intervals = [(Fraction(a) * lo, Fraction(b) * hi) for a, b in brackets]
    start, end = intervals[0]
    ref = [Fraction(str(v)) for v in reference]
    # Each independent sample can move over [l,r] after subtracting its
    # reference-time difference from the first observation.
    bands = [
        (a + ref[0] - d, b + ref[0] - d, 1 / d**2)
        for (a, b), d in zip(intervals[1:], ref[1:])
    ]
    knots = sorted(
        {start, end} | {s for l, r, _ in bands for s in (l, r) if start < s < end}
    )
    candidates = set(knots)
    for a, b in itertools.pairwise(knots):
        # Between consecutive knots, terms are either zero or quadratic.
        mid = (a + b) / 2
        active = [(l if mid < l else r, w) for l, r, w in bands if mid < l or mid > r]
        if active:
            root = sum(x * w for x, w in active) / sum(w for _, w in active)
            if a < root < b:
                candidates.add(root)
    low2 = min(
        sum(w * max(0, l - s, s - r) ** 2 for l, r, w in bands) for s in candidates
    )
    high2 = max(
        sum(w * max(abs(l - s), abs(r - s)) ** 2 for l, r, w in bands)
        for s in (start, end)
    )
    low = sqrt_box(10000 * low2 / len(bands))[0]
    high = sqrt_box(10000 * high2 / len(bands))[1]
    return math.nextafter(float(low), 0.0), math.nextafter(float(high), math.inf)


def _continuous_front(trace, mode):
    """Never identify a missing azimuth with zero radius or bridge a gap."""
    if mode == "cylinder":
        import numpy as np

        missing = np.flatnonzero(trace["front50_rays"] != 32)
        if len(missing):
            return trace[: missing[0]]
    return trace


def _references(p, trace, metrics, checks, notes, curves):
    import numpy as np

    if p["count"]:
        return
    t = trace["time_s"]
    if p["mode"] == "still":
        length, d, gas, rho = p["length"], p["depth"], p["gas"], p["rho"]
        force = 0.5 * 9.81 * length * (gas * (length / 4) ** 2 + (rho - gas) * d * d)
        moment = 9.81 * length * (gas * (length / 4) ** 3 + (rho - gas) * d**3) / 6
        gauge = 9.81 * (
            gas * (length / 4 - p["py"]) + (rho - gas) * max(0.0, d - p["py"])
        )
        ordered = float(trace["wall_N"][-1] - trace["wall_reorder_N"][-1])
        metrics.extend(
            [
                ["static_force", "静水理論の壁荷重", "N", force],
                ["ordered_force", "液体をセル下側に寄せた静水荷重", "N", ordered],
                ["static_moment", "静水理論の底辺回りのモーメント", "N·m", moment],
                ["static_probe", "静水理論のプローブ圧", "Pa", gauge],
            ]
        )
        checks.append(
            [
                "静水荷重の理論差",
                100 * abs(float(trace["wall_N"][-1]) / force - 1),
                "<=",
                0.5,
                "%",
            ]
        )
        checks.append(
            [
                "セル下側に寄せた静水荷重の理論差",
                100 * abs(ordered / force - 1),
                "<=",
                0.001,
                "%",
            ]
        )
        notes.append(
            "静水解は液相と気相を鋭い界面で分けます。界面を含むセルの混合密度と積分には格子誤差があります。"
        )
    elif p["mode"] == "wave":
        target, observed, rms = _wave(t, trace["mode_m"], p)
        metrics.extend(
            [
                ["wave_theory", "線形理論の周期", "s", target],
                ["wave_rms", "一次振幅の理論差 RMS / 初期振幅", "%", rms * 100],
            ]
        )
        curves.append(
            _curve("一次モードの振幅", "時刻 (s)", "振幅 (m)", t, trace["mode_m"])
        )
        if observed is not None:
            metrics.append(["wave_period", "零交差から求めた周期", "s", observed])
            checks.append(
                ["周期の線形理論差", 100 * abs(observed / target - 1), "<=", 2.0, "%"]
            )
        else:
            notes.append(
                f"一次モードの零交差が 2 回に届いていません。線形理論の 1 周期は {target:.4g} s です。"
            )
        notes.append(
            "波との比較は剛な蓋をもつ非粘性二層の微小振幅理論です。有限振幅や粘性による差も含みます。"
        )
    elif (
        p["mode"] in _MM
        and p["depth"] == 0
        and p["rise"] == p["width"] == 0.05715
        and p["length"] == 0.4572
        and p["nu"] == 0.000001
        and p["rho"] == 1000
        and p["gas"] == 1.2
    ):
        targets, reference = _MM[p["mode"]]
        label = "表 1 の平面水柱" if p["mode"] == "gate" else "表 5 の円柱"
        measured = _continuous_front(trace, p["mode"])
        times, brackets = _arrival_samples(
            measured["time_s"], measured["front50_m"], p["width"], targets
        )
        notes.append(
            f"Martin・Moyce（1952）{label}と比較。底層液体率 0.5 を先端とし、論文同様 Z=1.44 で時刻を合わせます。"
        )
        checks.append(["観測した実験評価点の数", len(times), ">=", len(targets), "点"])
        if len(times) == len(reference):
            diff = np.asarray(times) - reference
            rms = np.sqrt(np.mean(((diff[1:] - diff[0]) / reference[1:]) ** 2))
            low, high = _timing_range(brackets, p["width"], reference)
            metrics.extend(
                [
                    ["mm_shift", "実験と合わせた時刻の補正量", "1", -float(diff[0])],
                    ["mm_rms", "先端到達時間の補正後相対 RMS", "%", 100 * float(rms)],
                    ["mm_time_low", "同じ観測区間内の補間による RMS 下限", "%", low],
                    ["mm_time_high", "同じ観測区間内の補間による RMS 上限", "%", high],
                ]
            )
            checks.append(["先端到達時間と実験の差", 100 * float(rms), "<=", 5.0, "%"])
            notes.append(
                "到達時刻を同じ記録区間の中で自由に変え、全点共通の時刻補正を施した場合の範囲です。"
                "記録間で見逃した先端、実験のばらつき、計算の刻み幅を変えた場合は含みません。"
            )
            if low > 5.0:
                notes.append(
                    "時刻の補間方法だけを変えても、今回の観測区間では 5 % の基準に届きません。"
                )
        else:
            notes.append(
                f"先端が到達した評価点は {len(times)} / {len(reference)} 点です。全点の比較は保留です。"
            )
            if p["mode"] == "cylinder":
                cap = float(trace["front50_cap_m"].max())
                if cap < targets[len(times)] * p["width"]:
                    notes.append(
                        f"次の評価点 Z={targets[len(times)]:g} は、記録した全時刻の底層液体率を"
                        "双線形補間しても全方位で到達不能です。方向数を増やしても届きません。"
                    )
        fixed = _arrival(t, trace["front1mm_m"], p["width"], targets)
        if len(fixed) == len(reference):
            diff = np.asarray(fixed) - reference
            rms = np.sqrt(np.mean(((diff[1:] - diff[0]) / reference[1:]) ** 2))
            metrics.append(
                [
                    "mm_1mm",
                    "参考・等価水深 1 mm での到達時間差 RMS",
                    "%",
                    100 * float(rms),
                ]
            )
            notes.append(
                "薄い水膜では先端判定が格子に依存します。等価水深 1 mm は感度の確認用です。"
            )


def solve(p, folder, progress):
    import numpy as np

    p, args, n, steps, frames, stride, volume = _controls(p)
    progress(0.01, f"KASUMI 水槽 {n} × {n // 4} × {n}")
    movie = []
    with TemporaryDirectory(dir=folder) as tmp:
        work = Path(tmp)
        _execute(args, work, progress)
        trace = _table(work, "gauges.csv", steps)
        info = _table(work, "projection.csv", 1)[0]
        wall = _table(work, "wall.csv", n // 4)
        section = _table(work, "surface.csv", n)
        count = p["count"]
        if count:
            bodies = _table(work, "bodies.csv", (steps + 1) * count)
        t = trace["time_s"]
        if not (
            np.array_equal(trace["step"], np.arange(1, steps + 1))
            and (np.diff(t) > 0).all()
            and math.isclose(t[-1], p["duration"], rel_tol=1.0e-6)
        ):
            raise RuntimeError("最終時刻または出力時刻の順序が不正です。")
        err = float(np.max(np.abs(trace["water_m3"] / volume - 1)))
        div = float(np.max(trace["div_per_s"]) * t[0])
        spill = float(max(np.max(trace["alpha_over"]), np.max(trace["alpha_under"])))
        if div > 0.02 or spill > 0.02 or err > 0.005:
            raise RuntimeError(
                f"水槽の時間発展が未収束です。発散×出力間隔 {div:.4g}、体積率逸脱 {spill:.4g}、"
                f"液量差 {100 * err:.4g} %。時間間隔を下げるか多重格子サイクル数を増やしてください。"
            )
        h = float(info["h_m"])
        progress(0.88, "水圧と水面を復元")
        _fields(work, folder, "fields.f32", "fields.npz", n, h)
        if count:
            _tracks(folder, bodies, count)
        for i in range(frames):
            name = f"frame-{i:03d}.npz"
            _fields(work, folder, f"frame-{i}.f32", name, n // stride, h * stride)
            movie.append([name, float(t[i * (steps - 1) // (frames - 1)])])
        for file in work.glob("*.csv"):
            file.replace(folder / file.name)
    peak = int(np.argmax(trace["wall_N"]))
    force, bound = float(trace["wall_N"][-1]), float(info["force_error_N"])
    wall_error = _sampled_peak_error(trace["wall_N"], trace["force_error_N"])
    probe_error = _sampled_peak_error(trace["probe_Pa"], trace["pressure_error_Pa"])
    combined = trace["force_error_N"] + trace["wall_reorder_N"]
    combined = np.where(combined > 0.0, np.nextafter(combined, math.inf), 0.0)
    peak_combined = _sampled_peak_error(trace["wall_N"], combined)
    parts = int(trace["parts"].sum())
    metrics = [
        ["wall_peak", "右壁の最大荷重", "N", float(trace["wall_N"][peak])],
        ["peak_time", "最大荷重の記録時刻", "s", float(t[peak])],
        ["peak_error", "最大荷重の圧力補正誤差上限", "N", wall_error],
        [
            "peak_combined",
            "最大荷重の変動上限（圧力補正と鉛直配置）",
            "N",
            peak_combined,
        ],
        ["wall", "終了時の右壁荷重", "N", force],
        ["wall_error", "最終圧力補正による荷重誤差上限", "N", bound],
        [
            "wall_reorder",
            "終了時のセル内鉛直配置による荷重変動上限",
            "N",
            float(trace["wall_reorder_N"][-1]),
        ],
        [
            "wall_extra",
            "終了時の非静水圧荷重",
            "N",
            force - float(trace["wall_hydro_N"][-1]),
        ],
        [
            "moment",
            "右壁の底辺まわりのモーメント（−z 正）",
            "N·m",
            float(trace["wall_moment_Nm"][-1]),
        ],
        [
            "moment_mixed",
            "混合密度の静水頭を積分したモーメント",
            "N·m",
            float(trace["wall_mixed_Nm"][-1]),
        ],
        [
            "moment_lower",
            "鉛直配置によるモーメント下限",
            "N·m",
            float(trace["wall_lower_Nm"][-1]),
        ],
        [
            "moment_upper",
            "鉛直配置によるモーメント上限",
            "N·m",
            float(trace["wall_upper_Nm"][-1]),
        ],
        [
            "moment_error",
            "最終圧力補正によるモーメント誤差上限",
            "N·m",
            float(info["moment_error_Nm"]),
        ],
        ["level_peak", "プローブの最高等価水位", "m", float(trace["level_m"].max())],
        ["probe_peak", "プローブの最大ゲージ圧", "Pa", float(trace["probe_Pa"].max())],
        ["probe_peak_error", "最大ゲージ圧の圧力補正誤差上限", "Pa", probe_error],
        ["probe", "終了時のゲージ圧", "Pa", float(trace["probe_Pa"][-1])],
        [
            "point_error",
            "終了時の全セルの圧力補正誤差上限",
            "Pa",
            float(info["pressure_error_Pa"]),
        ],
        ["probe_static", "終了時の局所静水圧", "Pa", float(trace["hydro_Pa"][-1])],
        ["probe_extra", "終了時の非静水圧", "Pa", float(trace["nonhydro_Pa"][-1])],
        ["probe_q", "終了時の動圧", "Pa", float(trace["dynamic_Pa"][-1])],
        [
            "probe_lower",
            "終了時の鉛直配置による圧力下限",
            "Pa",
            float(trace["probe_lower_Pa"][-1]),
        ],
        [
            "probe_upper",
            "終了時の鉛直配置による圧力上限",
            "Pa",
            float(trace["probe_upper_Pa"][-1]),
        ],
        ["volume", "終了時の液体体積", "m³", float(trace["water_m3"][-1])],
        ["h", "格子幅", "m", h],
        ["steps", "流体更新数", "", parts],
        [
            "extra_cycles",
            "追加の圧力補正サイクル数",
            "",
            int(trace["extra_cycles"].sum()),
        ],
    ]
    checks = [
        ["液体体積の最大相対変化", 100 * err, "<=", 0.01, "%"],
        ["入力の最大流出 Courant 数", float(trace["cfl"].max()), "<=", 0.800001, "1"],
        ["最大発散 × 出力間隔", div, "<=", 0.001, "1"],
        [
            "圧力補正の最大残差 / 許容残差",
            float(trace["residual_ratio"].max()),
            "<=",
            1.0,
            "1",
        ],
        [
            "各更新の最大発散 × その刻み幅",
            float(trace["imbalance"].max()),
            "<=",
            0.00001,
            "1",
        ],
        ["制限前の体積率逸脱", spill, "<=", 0.0001, "1"],
        [
            "最終圧力補正の荷重誤差上限（荷重の 0.5 %）",
            bound,
            "<=",
            0.005 * abs(force),
            "N",
        ],
        [
            "最大荷重の圧力補正誤差上限（最大の 0.5 %）",
            wall_error,
            "<=",
            0.005 * abs(float(trace["wall_N"][peak])),
            "N",
        ],
    ]
    curves = [
        _curve("右壁の圧力荷重", "時刻 (s)", "荷重 (N)", t, trace["wall_N"]),
        _curve("プローブの等価水位", "時刻 (s)", "水位 (m)", t, trace["level_m"]),
        _curve("プローブのゲージ圧", "時刻 (s)", "圧力 (Pa)", t, trace["probe_Pa"]),
        _curve("非静水圧の成分", "時刻 (s)", "圧力 (Pa)", t, trace["nonhydro_Pa"]),
        _curve(
            "終了時の水面断面",
            "x (m)",
            "等価水位 (m)",
            section["x_m"],
            section["level_m"],
        ),
        _curve(
            "右壁の幅平均圧力",
            "高さ y (m)",
            "圧力 (Pa)",
            wall["y_m"],
            wall["mean_pressure_Pa"],
        ),
    ]
    notes = [
        (
            f"閉鎖水槽は {p['length']:g} × {p['length'] / 4:g} × {p['length']:g} m、鉛直は +y。"
            f"計測点は ({p['px']:g}, {p['py']:g}, {p['pz']:g}) m。水位は液体体積率の鉛直積分です。"
        ),
        "上蓋の平均圧をゼロに定めます。ゲージ圧は局所静水圧と非静水圧の和です。動圧は速さから別に求めます。",
        (
            f"右壁は x = {p['length']:g} m。荷重は気相を含む圧力のみで、最大値は {steps} 回の記録中の値です。"
            "誤差上限は各記録時刻の暫定速度・密度を固定して圧力補正を厳密に解き直す場合だけに適用します。"
            "過去の誤差の伝播、記録間のピーク、実現象との差は含みません。"
        ),
        "鉛直配置の幅は各セルの液量と非静水圧を固定し、液体をセル内の下側または上側に寄せた場合の幅です。",
        "モーメントの上下限は静水頭を高さ方向に積分して求めます。セル中心圧に腕の長さを掛けた値には中点則の誤差も残ります。",
        "終了時の等価水面は surface.vtk、右壁全体のセル圧は wall.vtk で開けます。",
    ]
    with np.load(folder / "fields.npz") as data:
        centre = _pressure_centre(
            data["liquid"][:, :, -1].T,
            h,
            float(info["g_mps2"]),
            float(info["rho_liquid_kgm3"]),
            float(info["rho_gas_kgm3"]),
            force,
            float(trace["wall_mixed_Nm"][-1]),
            bound,
            float(info["moment_error_Nm"]),
        )
    if p["substeps"] > 1:
        notes.append(
            f"出力間隔を {p['substeps']} 等分し、流出 Courant 数に応じてさらに分割します。"
            "最大荷重と先端の到達時刻は元の出力時刻で評価します。"
        )
    if centre is None:
        notes.append(
            "圧力補正とセル内配置を考慮すると右壁の合力がゼロとなる可能性を排除できず、"
            "終了時の作用高さを表示できません。"
        )
    else:
        metrics.extend(
            [
                ["centre_low", "終了時の右壁合力の作用高さ下限", "m", centre[0]],
                ["centre_high", "終了時の右壁合力の作用高さ上限", "m", centre[1]],
            ]
        )
        notes.append(
            "作用高さは混合密度の静水頭を積分したモーメントと荷重から求めます。"
            "同じ鉛直配置で両方を変化させ、圧力補正誤差も加えた範囲です。"
        )
    if peak == steps - 1:
        notes.append(
            "右壁の最大荷重を終了時刻に記録しました。その後のピークを調べるには計算時間を延ばしてください。"
        )
    if frames and stride > 1:
        notes.append(
            f"動画は {stride}³ セルごとの体積平均です。fields.npz と計測値は元の {n} 分割を使います。"
        )
    if float(trace["top_alpha"].max()) > 0.01:
        notes.append(
            f"上蓋に隣接するセルで液体率が最大 {float(trace['top_alpha'].max()):.3g} です。蓋の影響に注意してください。"
        )
    if p["mode"] in _MM and p["depth"] == 0:
        label = "位置 x (m)" if p["mode"] == "gate" else "平均半径 (m)"
        measured = _continuous_front(trace, p["mode"])
        if len(measured) >= 2:
            curves.append(
                _curve(
                    "乾床の先端（底層液体率 0.5）",
                    "時刻 (s)",
                    label,
                    measured["time_s"],
                    measured["front50_m"],
                )
            )
        curves.append(
            _curve("等価水深 1 mm の位置", "時刻 (s)", label, t, trace["front1mm_m"])
        )
        metrics.append(
            ["film_threshold", "底層液体率 0.5 に相当する底層内の水深", "mm", 500 * h]
        )
        if p["mode"] == "cylinder":
            metrics.extend(
                [
                    [
                        "front_cap",
                        "全方位・全記録での先端半径上限",
                        "m",
                        float(trace["front50_cap_m"].max()),
                    ],
                    [
                        "rays50_min",
                        "先端を観測した方向数の最小値",
                        "方向",
                        int(trace["front50_rays"].min()),
                    ],
                ]
            )
            notes.append(
                "原点を中心とする四分円柱です。32 方向で底層の先端半径を求め平均しました。"
            )
            if len(measured) < len(trace):
                notes.append(
                    f"時刻 {t[len(measured)]:.5g} s から欠測があります。"
                    "先端の平均半径と到達時刻の評価は、全方向を連続して観測できた期間までです。"
                )
    if count:
        rejected = int(trace["rejected"].sum())
        metrics.append(["rejected", "力積の事前判定で棄却した点", "", rejected])
        checks.append(
            [
                "検出した物体間の最大貫入",
                float(trace["overlap_m"].max()),
                "<=",
                0.05 * min(p["a"], p["b"]),
                "m",
            ]
        )
        for j in range(count):
            block = bodies[j::count]
            dx = float(block["x_m"][-1] - block["x_m"][0])
            metrics.append([f"drift{j + 1}", f"物体 {j + 1} の x 変位", "m", dx])
            curves.append(
                _curve(
                    f"物体 {j + 1} の鉛直運動",
                    "時刻 (s)",
                    "重心 y (m)",
                    block["time_s"],
                    block["y_m"],
                )
            )
        first = bodies[::count]
        for direction in ("x", "z"):
            curves.append(
                _curve(
                    f"第 1 物体の {direction} 座標",
                    "時刻 (s)",
                    f"重心 {direction} (m)",
                    first["time_s"],
                    first[f"{direction}_m"],
                )
            )
        notes.append(
            "漂流体は有効浮力と 6 点の力積交換で追跡し、占有体積を液体から除いていません。"
            "全重心・速度・姿勢軸は bodies.csv、軌跡は tracks.vtk に保存しました。"
        )
        notes.append(
            "力積交換の緩和は更新ごとに働きます。壁近くの反トルク、丸め後の散逸、連続時間の衝突は保証されません。"
        )
    _references(p, trace, metrics, checks, notes, curves)
    progress(1.0, "水圧・荷重・液量の集計完了")
    return {
        "dim": 3,
        "method": "KASUMI Transport・可変密度 MAC・多重格子圧力補正",
        "scope": "閉鎖水槽内の非圧縮気液。自由滑り壁。熱・表面張力・圧縮波・構造応力は対象外です。",
        "fields": _FIELDS,
        "metrics": metrics,
        "checks": checks,
        "curves": curves,
        "notes": notes,
        "frames": movie,
    }
