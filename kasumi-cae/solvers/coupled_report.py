"""From a single motion archive to fields, certified intervals and replay."""

import csv
import io
import json
from fractions import Fraction as Q

import numpy as np

from . import coupled_archive as archive
from .coupled_bounds import BITS, outward
from .coupled_encounter import NAME as CONTACT
from .coupled_encounter import arrivals, locate
from .coupled_fields import CHANNELS, FIELDS, bounds, diagnostics, sample
from .coupled_grid import GAS, SOLID, WATER, build
from .coupled_load import RAY, Incident, vortex
from .coupled_step import integrate
from .rectilinear import write_vtk

SCOPE = (
    "固定した三次元参照格子で、圧縮性の気体と水、粘弾性固体の微小変形を解きます。"
    "初期渦を用いて各列の入射衝撃を指定します。単位はすべて無次元です。"
    "保証は量子化した同じ格子・4分割の照射・節点圧力の線形補間に対するものです。"
    "連続体の空間離散化誤差、入射波の反射による前線の変形、砕波、大変形は対象外です。"
)


def _conversion(q):
    x = float(q)
    return max(abs(q - Q.from_float(x)), abs(q - Q(str(x))))


def _interval(center, radius, positive=False, lower=False):
    extra = _conversion(center)
    lo = center if lower else center - radius
    return {
        "value": float(center),
        "radius": outward(radius + extra),
        "lo": outward(max(0, lo) if positive else lo, False),
        "hi": outward(center + radius),
    }


def _point(i, g, r, limits, info):
    series = [
        _interval(v, b, k < 5, k == 0)
        for k, (v, b) in enumerate(zip(r["values"], r["bars"], strict=True))
    ]
    total = _interval(r["total"], r["total_bar"], True)
    return {
        "step": i,
        "time": i / g.tick,
        "channels": series,
        "total": total,
        "stopped": float(r["stopped"]),
        # Include the CSV centre conversion in the rational stop radius.
        "net_error": outward(
            abs(r["total"] - r["stopped"]) + r["total_bar"] + _conversion(r["stopped"])
        ),
        "reported": {k: outward(v) for k, v in limits.items()},
        "budget": [outward(q) for q in r["budgets"]],
        **info,
    }


def _exact(i, r, limits, energy):
    def rational(q):
        return (
            [archive.encode(x) for x in q] if isinstance(q, list) else archive.encode(q)
        )

    return {
        "step": i,
        "mechanical": archive.encode(energy),
        "envelope": {k: rational(v) for k, v in limits.items()},
        **{k: rational(v) for k, v in r.items()},
    }


def _csv(headers, rows):
    f = io.StringIO()
    csv.writer(f, lineterminator="\n").writerows([headers, *rows])
    return f.getvalue().encode("utf-8-sig")


def _outputs(folder, name, data, verify):
    path = folder / name
    if verify:
        if path.is_symlink() or path.read_bytes() != data:
            raise ValueError(f"{name} が三相格子の再計算と一致しません。")
    else:
        path.write_bytes(data)


def _save_fields(folder, name, f, verify):
    path = folder / name
    if verify:
        if path.is_symlink():
            raise ValueError("計算結果以外のファイルを参照しています。")
        with np.load(path, allow_pickle=False) as saved:
            if sorted(saved.files) != sorted(f):
                raise ValueError(f"{name} の場の一覧が異なります。")
            for key, v in f.items():
                actual = saved[key]
                if (
                    actual.dtype != v.dtype
                    or actual.shape != v.shape
                    or actual.tobytes() != v.tobytes()
                ):
                    raise ValueError(
                        f"{name} の {key} が三相格子の再計算と一致しません。"
                    )
    else:
        np.savez_compressed(path, **f)
    if name == "fields.npz":
        out = io.BytesIO()
        write_vtk(
            out,
            f,
            FIELDS,
            "KASUMI coupled tank - nondimensional reference cell centres",
            vector_name="velocity",
        )
        _outputs(folder, "coupled.vtk", out.getvalue(), verify)


def _long_rows(history):
    for state in history:
        for (key, name), q in zip(CHANNELS, state["channels"], strict=True):
            yield [
                state["step"],
                state["time"],
                key,
                name,
                q["value"],
                q["lo"],
                q["hi"],
                q["radius"],
            ]


def _curves(history):
    def line(title, f):
        return {
            "title": title,
            "x": "時刻",
            "y": "無次元量",
            "data": [[v["time"], f(v)] for v in history],
        }

    return [
        line("物理加熱の合計", lambda r: r["total"]["value"]),
        line("停止時の総誤差上限", lambda r: r["net_error"]),
        line("水面の最大変位", lambda r: r["surface"]),
        line("固体の最大垂直ひずみノルム", lambda r: r["strain"]),
        line("気体中の最大渦度", lambda r: r["curl"]),
        line("面速度の誤差上限", lambda r: r["reported"]["velocity"]),
        line("変位の誤差上限", lambda r: r["reported"]["displacement"]),
        *[
            line("累積 · " + name, lambda r, j=j: r["channels"][j]["value"])
            for j, (_, name) in enumerate(CHANNELS)
        ],
    ]


def _checks(r, history):
    # Compare to a nonnegative lower bound. A zero denominator never
    # manufactures a small relative error. The limits are engineering
    # diagnostics. They are not assumptions in Archive.solve.
    lo = max(Q(0), r["total"] - r["total_bar"])
    return [
        ["物理加熱の下限が正", int(lo > 0), ">=", 1, ""],
        [
            "加熱合計の誤差上限（下限の 0.1% 以内）",
            history[-1]["total"]["radius"],
            "<=",
            outward(lo / 1000, False),
            "",
        ],
        [
            "反復停止差の絶対上限（下限の 0.1% 以内）",
            outward(abs(r["values"][7]) + r["bars"][7]),
            "<=",
            outward(lo / 1000, False),
            "",
        ],
        [
            "停止値の総誤差上限（下限の 1% 以内）",
            history[-1]["net_error"],
            "<=",
            outward(lo / 100, False),
            "",
        ],
        [
            "流体の体積ひずみ · 線形化の目安",
            max(x["compression"] for x in history),
            "<=",
            0.10,
            "",
        ],
        [
            "固体の垂直ひずみノルム · 線形化の目安",
            max(x["strain"] for x in history),
            "<=",
            0.10,
            "",
        ],
    ]


NOTES = [
    "圧力差と初期渦の法線速度から入射線の強さと速さを設定します。気体・水・固体が共有する法線運動、弾性応力、粘性、界面抵抗は同時に解きます。",
    "5項は目標格子の累積熱量です。面積積分差は照射を各面の4点から指定の積分則へ替えた差です。時間差には衝撃加熱の標本化も入ります。",
    "停止値は入射加熱の標本値と外力仕事から機械エネルギーの増分を引いた量です。3つの差を足すと、停止値から物理加熱を引いた差になります。",
    "色は各セルへの配分です。共有行の熱は受け持つセルへ等配分します。保証区間は各時刻の全領域積分に対応します。",
    "品質の目安は加熱合計の下限に対する割合と、線形化のためのひずみ指標です。合格しても物性や連続体モデルの妥当性までは保証しません。",
]


def _effective(g, p):
    """Recover dimensional factors from the actual quantized damper rows."""
    from .coupled_grid import DRAG, FLUID, INTERNAL, SLIP

    rows = g.share.tocsc()
    owner = g.material.ravel()[rows.indices[rows.indptr[:-1]]]
    changes = []
    metrics = []

    def scaled(key, label, index, divisor, nominal):
        values = np.unique(g.r[index])
        if not values.size:
            return
        if len(values) != 1:
            raise ArithmeticError(f"{label} の行係数がそろっていません。")
        q = Q(int(values[0]), g.Rscale) / divisor
        metrics.append([key, label + "（実効値）", "", float(q)])
        if q != nominal:
            changes.append(f"{label} は {float(nominal):.10g} → {float(q):.10g}")

    scaled(
        "effective_drag",
        "気液抵抗",
        (g.kind == DRAG) & (g.k == 0),
        Q(g.n, 4),
        Q(str(p["drag"])),
    )
    scaled(
        "effective_slip", "固体界面摩擦", g.kind == SLIP, Q(g.n, 4), Q(str(p["slip"]))
    )
    for medium, key, phase, den in [
        (GAS, "gas", "気体", 512),
        (WATER, "water", "水", 128),
        (SOLID, "solid", "固体", 32),
    ]:
        kinds = (g.kind == INTERNAL) | (g.kind == FLUID)
        for suffix, tag, norm, block in [
            ("normal", "垂直", 2, slice(g.cells, 4 * g.cells)),
            ("shear", "せん断", 1, slice(4 * g.cells, None)),
        ]:
            mask = np.zeros_like(kinds)
            mask[block] = True
            scaled(
                f"effective_{key}_{suffix}",
                phase + "の粘性係数・" + tag,
                mask & kinds & (owner == medium),
                norm * g.n**2,
                Q(1, den),
            )
    return metrics, changes


def _make_report(g, a, p, result, history, frames, points, site):
    rec = result["records"]
    quality = rec.ledger(a.sweep(p["steps"]))
    stop = history[-1]
    n = rec.fine.order
    stats = result["iterations"]
    metrics = [
        ["total", "物理加熱合計", "", stop["total"]["value"]],
        ["heat_bound", "加熱合計の誤差上限", "", stop["total"]["radius"]],
        ["stopped", "停止時の読み値", "", stop["stopped"]],
        ["net_error", "停止値の総誤差上限", "", stop["net_error"]],
        ["velocity_bound", "面速度の誤差上限", "", stop["reported"]["velocity"]],
        [
            "displacement_bound",
            "面変位の誤差上限",
            "",
            stop["reported"]["displacement"],
        ],
        ["surface", "水面の最大変位", "", stop["surface"]],
        ["strain", "固体の最大垂直ひずみノルム", "", stop["strain"]],
        ["contacts", "入射圧が作用する気固界面", "面", stop["contacts"]],
        ["curl", "気体の最大渦度", "", stop["curl"]],
        ["work", "外力仕事", "", float(quality["load_work"])],
        [
            "initial",
            "初期の機械エネルギー",
            "",
            float(rec.scale.measured(result["initial"])),
        ],
        [
            "final",
            "終端の機械エネルギー",
            "",
            float(rec.scale.measured(result["final"])),
        ],
        ["iterations", "最大反復数", "回", max(count for count, _ in stats)],
        [
            "limited",
            "反復上限に達した区間",
            "段",
            sum(1 for _, status in stats if status),
        ],
        ["cells", "参照セル", "", g.cells],
        ["faces", "面の自由度", "", g.mass2.size],
        ["order", "変位多項式の次数", "", n],
        ["steps", "時間分割数", "", p["steps"]],
        *[
            [key, label, "", item["value"]]
            for (key, label), item in zip(CHANNELS, stop["channels"], strict=True)
        ],
    ]
    effective, changes = _effective(g, p)
    metrics.extend(effective)
    notes = list(NOTES)
    if changes:
        notes.insert(
            0,
            "係数を格子・時間分割に合わせて丸めています。"
            + "、".join(changes)
            + "。保証は丸めた後の値に適用します。",
        )
    else:
        notes.append("粘性・界面抵抗の係数はこの格子と時間分割で設定値どおりです。")
    notes.append(
        "照射前の基準マッハ数は格子記録で 1/4096 刻みです。入射位置・速さ・初期速度にも量子化があります。"
    )
    if n == 2:
        notes.insert(
            0,
            "時間分割に対して応答が速いため、速度の線形補間で上限を計算しました。時間分割を増やすと上限を絞れます。",
        )
    if any(status for _, status in stats):
        notes.insert(
            0,
            "反復上限に達した区間があります。保存した速度を使って、残差から誤差上限を再評価しています。",
        )
    if not np.any(a.normal):
        notes.insert(
            0,
            "入射線に働く初期渦の法線成分はゼロです。渦の設定値、解像度、物体と水面の位置を確認してください。",
        )
    return {
        "dim": 3,
        "method": "三相連成 · 陰的中点法と前処理付き共役勾配法",
        "scope": SCOPE,
        "metrics": metrics,
        "fields": FIELDS,
        "frames": frames,
        "checks": _checks(quality, history),
        "curves": _curves(history),
        "notes": notes,
        "coupled": {
            "version": 4,
            "encounter": site.display(_interval) if site else None,
            "n": g.n,
            "dof": g.mass2.size,
            "rows": len(g.k),
            "order": n,
            "mesh": [
                int(np.count_nonzero(g.material == j)) for j in (GAS, WATER, SOLID)
            ],
            "surface_faces": int(g.surface.size),
            "four": a.four,
            "range": [float(a.strength.min() / RAY), float(a.strength.max() / RAY)],
            "channels": CHANNELS,
            "samples": points,
            "bits": BITS,
            "theorem": "Kasumi.Grid.Integer.Sparse.Archive.coupled",
        },
    }


def _run(p, folder, progress, verify):
    progress(0.02, "三相の参照格子と物体を作成")
    g = build(p)
    v0 = vortex(g, p)
    a = Incident(g, p, v0)
    witness = folder / archive.NAME
    if verify and witness.is_symlink():
        raise ValueError("格子記録にシンボリックリンクは使えません。")
    stored = archive.velocities(witness, g) if verify else None
    count = p["steps"]
    keep = set(np.rint(np.linspace(0, count, min(33, count + 1))).astype(int).tolist())
    frames = []
    history = []
    points = []
    exact = []
    readings = []
    initial = None
    site = previous = None
    events = arrivals(g, a, p)

    def record(i, d, v, rec):
        nonlocal initial, site, previous
        shock = a.sweep(i)
        r = rec.ledger(shock)
        energy = rec.scale.measured(rec.scale.energy(d, v))
        if initial is None:
            initial = energy
        if r["sampled"] + r["load_work"] + initial - energy != r["stopped"]:
            raise ArithmeticError(f"第{i}段の熱収支が閉じません。")
        limits = bounds(g, i, rec)
        info = diagnostics(g, a, i, d, v)
        display = _point(i, g, r, limits, info)
        history.append(display)
        exact.append(_exact(i, r, limits, energy))
        readings.append(archive.quantities(r, limits, energy))
        if i in events:
            site = locate(g, a, v0, events[i], rec, limits, previous, r, site)
        previous = r
        if i in keep:
            f = sample(g, a, i, d, v, rec, shock, limits)
            name = f"frame-{i:03d}.npz" if i < count else "fields.npz"
            frames.append([name, display["time"]])
            points.append(display)
            _save_fields(folder, name, f, verify)

    progress(0.1, "気体渦・入射衝撃・共有界面の初期状態を確認")
    result = integrate(
        g, a, v0, p, stored=stored, output=record, progress=progress, confirm=verify
    )
    progress(0.86, "面速度から五つの加熱と三つの数値差を検証")
    if verify:
        archive.verify(witness, g, a, v0, result, readings, site)
        if {file.name for file in folder.glob("frame-*.npz")} != {
            f for f, _ in frames if f != "fields.npz"
        }:
            raise ValueError("三相格子の出力時刻の一覧が一致しません。")
    else:
        archive.write(witness, g, a, v0, result, readings, site)
    if site:
        _save_fields(folder, CONTACT, site.scene(g, a), verify)
    elif verify and (folder / CONTACT).exists():
        raise ValueError("到達時の格子記録が判定結果と一致しません。")
    manifest = {
        "format": "kasumi-coupled-3",
        "encounter": {
            "indices": site.indices,
            "values": list(map(archive.encode, site.observations)),
        }
        if site
        else None,
        "channels": [key for key, _ in CHANNELS],
        "bits": BITS,
        "budgets": ["iteration", "chosen", "target"],
        "degree": result["records"].fine.order,
        "amp": result["records"].fine.amp,
        "clock": g.tick,
        "states": exact,
    }
    _outputs(
        folder,
        "coupled-ledger.json",
        (json.dumps(manifest, allow_nan=False, indent=2) + "\n").encode(),
        verify,
    )
    _outputs(
        folder,
        "coupled-heat.csv",
        _csv(
            ["step", "time", "key", "label", "value", "lower", "upper", "radius"],
            _long_rows(history),
        ),
        verify,
    )
    _outputs(
        folder,
        "coupled-motion.csv",
        _csv(
            [
                "step",
                "time",
                "surface",
                "solid_strain",
                "fluid_dilatation",
                "gas_curl",
                "loaded_contacts",
                "velocity_bound",
                "displacement_bound",
                "total",
                "total_radius",
                "stopped",
                "net_error",
            ],
            (
                [
                    h["step"],
                    h["time"],
                    h["surface"],
                    h["strain"],
                    h["compression"],
                    h["curl"],
                    h["contacts"],
                    h["reported"]["velocity"],
                    h["reported"]["displacement"],
                    h["total"]["value"],
                    h["total"]["radius"],
                    h["stopped"],
                    h["net_error"],
                ]
                for h in history
            ),
        ),
        verify,
    )
    progress(0.97, "格子記録・時刻別の誤差上限・表示用の場を照合")
    return _make_report(g, a, p, result, history, frames, points, site)


def run(p, folder, progress):
    return _run(p, folder, progress, False)


def replay(p, folder, report):
    """Recompute the geometry, all iterates and every frame independently of the report."""
    expected = _run(p, folder, lambda *_: None, True)
    expected["primary"] = expected["metrics"][0]
    observed = {
        key: v for key, v in report.items() if key not in {"quality", "axes", "elapsed"}
    }
    if json.dumps(expected, sort_keys=True, allow_nan=False) != json.dumps(
        observed, sort_keys=True, allow_nan=False
    ):
        raise ValueError("三相格子の表示値または誤差幅が再計算と一致しません。")
    _outputs(
        folder,
        "metrics.csv",
        _csv(["id", "name", "unit", "value"], expected["metrics"]),
        True,
    )
    checks = [
        [label, v, op, goal, unit, v <= goal if op == "<=" else v >= goal]
        for label, v, op, goal, unit in expected["checks"]
    ]
    _outputs(
        folder,
        "checks.csv",
        _csv(["name", "value", "test", "limit", "unit", "passed"], checks),
        True,
    )
