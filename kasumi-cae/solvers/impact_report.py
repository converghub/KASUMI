"""Save and replay an impact experiment and its monitor enclosures."""

import csv
import io
import json
import math
from fractions import Fraction

import numpy as np

from .impact_core import I, evaluate, working_bits
from .impact_fields import FIELDS, frames, mid, samples, sampling_notes, vtk
from .impact_interval import precision
from .impact_inverse import supplement
from .impact_sensors import sensors

LABELS = {
    "shock": "衝撃加熱",
    "drag": "成分間抵抗",
    "viscous": "液体の粘性",
    "solid": "固体の粘性",
    "slip": "界面の滑り",
    "total": "五つの加熱の合計",
    "space": "空間誤差",
    "time": "時間誤差",
    "iteration": "反復誤差",
    "error": "符号付き誤差の合計",
    "error_lower": "保存した読みの符号付き誤差の下限",
    "error_upper": "保存した読みの符号付き誤差の上限",
    "error_cap": "保存した読みの絶対誤差の上限",
    "analytic_cap": "丸め前の絶対誤差の上限",
    "measured_rounding": "保存した読みの丸め誤差上限",
    "measured": "数値処理後の読み",
    "attained_lower": "波面位置が未知のときの誤差の下限",
    "attained_upper": "波面位置が未知のときの誤差の上限",
    "correction": "読みから差し引く最適定数",
    "corrected": "定数補正後の読み",
    "minimax_radius": "補正後の保存値の絶対誤差上限",
    "analytic_radius": "丸め前の定数補正後の最悪誤差上限",
    "corrected_rounding": "補正後の読みの丸め誤差上限",
    "initial": "初期内部エネルギー",
    "final": "最終内部エネルギー",
    "storage": "内部エネルギー変化",
    "exterior": "境界を通る正味の流出",
    "work": "可逆仕事",
    "incident": "入射衝撃波の加熱",
    "gas_echo": "気体反射波の加熱",
    "transmitted": "液体透過波の加熱",
    "liquid_echo": "液体反射波の加熱",
    "mass_time": "液体の粘性が働く質量時間",
    "fan_deficit": "液体膨張扇の質量時間",
    "width_start": "入射波のセル幅",
    "width_end": "固体波のセル幅",
    "bias_start": "初期の未解像運動エネルギー",
    "bias_end": "終端の未解像運動エネルギー",
    "peak_start": "初期の空間混合の上限",
    "peak_end": "終端の空間混合の上限",
    "time_step": "時間刻み",
    "time_cap": "時間誤差の絶対値上限",
    "iteration_cap": "反復誤差の絶対値上限",
    "stopped_drag": "反復打ち切り後の抵抗加熱",
    "be_drag": "後退オイラー法の抵抗加熱",
    "shock_mach": "入射衝撃波のマッハ数",
    "curl_incident": "渦度 y（入射前の中心）",
    "curl_post": "渦度 y（通過直後の中心）",
    "arrival": "固体に到達する時刻",
    "finish": "観測終了時刻",
    "x": "気液面の圧力上昇",
    "y": "液固面の圧縮応力上昇",
    "u": "気液面の速度",
    "v": "液固面の速度",
    "J": "圧縮された固体の体積比",
    "rho_liquid": "液体の初期密度",
    "rho_solid": "固体の初期密度",
    "sound_solid": "固体の縦波速度",
    "K": "入射波の割線係数",
    "ceiling": "適合する比熱比の上限",
}


def interpretations(f):
    """Exact binary64 and exact decimal interpretations of a saved number."""
    if not math.isfinite(f):
        raise OverflowError
    a, b = Fraction(f), Fraction(str(f))
    return I(min(a, b), max(a, b))


def directed(x, up):
    f = float(x)
    while True:
        v = interpretations(f)
        if v.lo >= x if up else v.hi <= x:
            return f
        f = math.nextafter(f, math.inf if up else -math.inf)


def printed(estimate, radius):
    """Move a real-arithmetic guarantee to the actual exported reading.

    The displayed decimal and the value seen by a binary64 client must
    both be covered, even if the analytical risk is below one ulp.
    """
    v = mid(estimate)
    shift = interpretations(v) - estimate
    allowance = abs(shift).hi
    return {
        "value": v,
        "shift": shift,
        "allowance": I(allowance),
        "radius": I(radius.hi + allowance),
    }


def export_limits(q, rec):
    res = {
        "measured": printed(q["measured"], q["error_cap"]),
        "corrected": printed(q["corrected"], q["minimax_radius"]),
    }
    measured = res["measured"]
    measured["bounds"] = I(q["error_lower"].lo, q["error_upper"].hi) + measured["shift"]
    for key in ("prior", "single", "both"):
        if "center" in rec[key]:
            res[key] = printed(rec[key]["center"], rec[key]["radius"])
    return res


def encode(x, exact):
    if isinstance(x, I):
        return (
            [str(x.lo), str(x.hi)]
            if exact
            else [
                directed(x.lo, False),
                directed(x.hi, True),
            ]
        )
    if isinstance(x, (list, tuple)):
        return [encode(v, exact) for v in x]
    if isinstance(x, dict):
        return {k: encode(v, exact) for k, v in x.items()}
    return x


def landmarks(p, r):
    g, l = r.gas, r.liquid
    i = g.source
    omega = I(Fraction(str(p["curl"])))
    return {
        "start": r.start,
        "arrival": r.arrival,
        "back": r.back,
        "finish": r.finish,
        "left": r.left,
        "right": r.right,
        "depth": r.depth,
        "s": i.s,
        "liquid_speed": l.source.s,
        "u": g.speed,
        "v": l.speed,
        "x": g.pressure,
        "y": l.pressure,
        "d": i.d,
        "gas_head": g.rear,
        "gas_tail": g.tip,
        "liquid_head": l.rear,
        "liquid_tail": l.tip,
        "rho_liquid": l.source.a.rho,
        "rho_solid": r.rho,
        "sound_solid": r.c,
        "J": r.J,
        "shock_mach": i.s / i.a.c,
        "curl_incident": omega,
        "curl_post": omega * i.a.r(i.d),
        "K": i.a.K(i.d),
        "ceiling": i.G,
        "Z": i.Z,
        "cv": i.a.cv,
        "q": i.a.q,
        "loaded": l.speed * r.tail,
        # Temperatures on every limiting state must be exportable even if
        # a thin layer falls between all display points.
        "temp_gas_initial": g.source.a.temp,
        "temp_gas_post": g.post.temp,
        "temp_gas_face": g.out.temp,
        "temp_liquid_initial": l.source.a.temp,
        "temp_liquid_post": l.post.temp,
        "temp_liquid_face": l.out.temp,
        "rho_gas_face": g.out.rho,
        "rho_liquid_face": l.out.rho,
        "ratio": l.source.a.load.z(i.d) / i.Z,
        "solid_ratio": r.Z / l.source.Z,
    }


def curves(r, q):
    a, T, b = mid(r.start), mid(r.arrival), mid(r.finish)
    times = [
        *np.linspace(a, 0.0, 41),
        *np.linspace(0.0, T, 41)[1:],
        *np.linspace(T, b, 41)[1:],
    ]
    shock, drag, gas, solid = [], [], [], []
    for t in times:
        water = max(t, 0.0)
        plate = max(t - T, 0.0)
        shock.append(
            [
                t,
                mid(q["incident"]) * (min(t, 0.0) - a) / (-a)
                + mid(q["gas_echo"]) * water / b
                + mid(q["transmitted"]) * min(water, T) / T
                + mid(q["liquid_echo"]) * plate / (b - T),
            ]
        )
        drag.append(
            [t, mid(q["drag"]) * math.expm1(-2 * (t - a)) / math.expm1(-2 * (b - a))]
        )
        gas.append([t, mid(r.gas.speed) * water])
        solid.append([t, mid(r.depth) + mid(r.liquid.speed) * plate])
    return [
        {"title": title, "x": "時刻", "y": label, "data": data}
        for title, label, data in [
            ("累積衝撃加熱", "加熱量", shock),
            ("累積抵抗加熱", "加熱量", drag),
            ("気液面の移動", "位置 x", gas),
            ("液固面の移動", "位置 x", solid),
        ]
    ]


def metric(name, label, enclosure):
    v = (
        directed(enclosure.hi, True)
        if "上限" in label
        else directed(enclosure.lo, False)
        if "下限" in label
        else mid(enclosure)
    )
    return [name, label, "", v]


def results(p):
    def experiment(values, r, q):
        return supplement(values, r, q), sensors(values, r, q)

    try:
        r, q, (rec, flux) = evaluate(p, experiment)
        with precision(working_bits(r.bits)):
            return render(p, r, q, rec, flux)
    except OverflowError as exc:
        raise ValueError(
            "区間または表示値が保存可能な範囲を超えています。物性と圧力の桁を確認してください。"
        ) from exc


def render(p, r, q, rec, flux):
    state = landmarks(p, r)
    if any(mid(x) <= 0 for k, x in state.items() if k.startswith("temp_")):
        raise ValueError(
            "温度が倍精度の正の表示範囲を下回ります。物性と圧力を確認してください。"
        )
    saved = export_limits(q, rec)
    measured, corrected = saved["measured"], saved["corrected"]
    payload = {
        "format": "kasumi-impact-1",
        "bisection_bits": r.bits,
        "interval_bits": working_bits(r.bits),
        "reflection": [r.gas.mode, r.liquid.mode],
        "state": state,
        "budget": q,
        "recovery": rec,
        "sensors": flux,
        "saved": saved,
    }
    cells = (
        q
        | state
        | {
            "analytic_cap": q["error_cap"],
            "analytic_radius": q["minimax_radius"],
            "error_lower": I(measured["bounds"].lo),
            "error_upper": I(measured["bounds"].hi),
            "error_cap": measured["radius"],
            "measured_rounding": measured["allowance"],
            "minimax_radius": corrected["radius"],
            "corrected_rounding": corrected["allowance"],
        }
    )
    metrics = [metric(k, label, cells[k]) for k, label in LABELS.items()]
    metrics += [metric("repeat", "再測定時の計算圧力上昇", rec["repeat"])]
    for name, label in [
        ("prior", "校正時"),
        ("single", "初回測定後"),
        ("both", "再測定後"),
    ]:
        if "radius" in rec[name]:
            metrics.append(
                metric(
                    name + "_center", label + "の入射加熱の推定値", rec[name]["center"]
                )
            )
            metrics.append(
                metric(
                    name + "_radius",
                    label + "の入射加熱の推定誤差上限",
                    saved[name]["radius"],
                )
            )
    if "pair" in rec:
        pair = rec["pair"]
        metrics += [
            metric("alt_heat", "比較物性の入射加熱", pair["incident"]),
            metric("alt_gap", "入射加熱の差", pair["gap"]),
            metric("alt_repeat", "比較物性の再測定圧力上昇", pair["repeat"]),
            metric(
                "noise_threshold",
                "必ず二物性を分離できる誤差の境界（未満）",
                I(pair["noise_threshold"].lo),
            ),
        ]
        # A binary64 value at the lower endpoint must also round down.
        metrics[-1][3] = directed(pair["noise_threshold"].lo, False)
    channels = (
        "shock",
        "drag",
        "viscous",
        "solid",
        "slip",
        "space",
        "time",
        "iteration",
    )
    for key in channels:
        metrics.extend(
            [
                metric(
                    "sensor_" + key + "_lower",
                    LABELS[key] + "の流束復元下限",
                    flux["bounds"][key],
                ),
                metric(
                    "sensor_" + key + "_upper",
                    LABELS[key] + "の流束復元上限",
                    flux["bounds"][key],
                ),
            ]
        )
    checks = [
        [name, directed(q[k].hi, True), "<=", 1e-22, ""]
        for k, name in [
            ("endpoint_defect", "内部エネルギーの端点差と積分値の照合"),
            ("closure", "境界流出と可逆仕事を含む熱収支"),
            ("defect_eight", "五つの加熱と三つの誤差の照合"),
        ]
    ] + [
        [
            "五つの加熱の正値性を確認",
            int(
                all(q[k].lo > 0 for k in ("shock", "drag", "viscous", "solid", "slip"))
            ),
            ">=",
            1,
            "",
        ],
        ["固体の体積比が正", int(r.J.lo > 0), ">=", 1, ""],
        [
            "時間誤差と反復誤差が負",
            int(
                min(q["time_log_gap"].lo, q["stop_log_gap"].lo) > 0
                and max(q["time"].hi, q["iteration"].hi) <= 0
            ),
            ">=",
            1,
            "",
        ],
        [
            "符号付き誤差の絶対値",
            directed(abs(q["error"]).hi, True),
            "<=",
            directed(q["error_cap"].hi, True),
            "",
        ],
        [
            "圧力測定に整合し得る比熱比の候補",
            len(rec["both"]["gamma"]),
            ">=",
            1,
            "区間",
        ],
        [
            "両方の圧力を同じ物性で説明できることを確認",
            int(rec["feasibility"] == "confirmed"),
            ">=",
            1,
            "",
        ],
        [
            "熱流束と全量から復元した八項の照合",
            sum(
                int(
                    q[k].lo <= flux["estimate"][k].hi
                    and q[k].hi >= flux["estimate"][k].lo
                )
                for k in channels
            ),
            ">=",
            len(channels),
            "項",
        ],
        [
            "熱流束の誤差範囲で正値条件を確認",
            int(flux["status"] == "positive"),
            ">=",
            1,
            "",
        ],
    ]
    times = frames(r)
    notes = [
        "時刻 0 に気液面、次に液固面で衝突します。反射波が気液面に戻るまでを扱います。",
        "可逆圧縮の仕事を分け、衝撃加熱には同じ密度への等エントロピー圧縮を超える分を使います。",
        "二つの成分と上下二層の合計です。画像の速度は＋成分が基準です。液体の膨張扇では粘性をゼロとします。",
        "時間・反復誤差は成分間抵抗の後退オイラー法、空間誤差は両端の波面セルで軸方向運動量を平均した影響です。他の項には解析式を使います。",
        "圧力測定は同じ入射条件で液体の密度だけを変えた二回の実験です。測定の候補区間には丸めと探索の不確かさを含めます。",
        "区間は保存した十進入力に対する Python の外向き評価です。図と VTK は浮動小数点の標本で、Lean が検査した対象は実数上の定理です。",
    ]
    notes.extend(sampling_notes(r, times, p))
    if rec["feasibility"] == "unresolved":
        notes.insert(
            0,
            "二回の圧力測定に共通する物性の存在を確認できません。候補区間は外側の推定にとどまります。",
        )
    if flux["status"] == "unresolved":
        notes.insert(
            0,
            "指定した熱流束の誤差では正値条件を保証できません。熱流束の測定精度を確認してください。",
        )
    if not rec["both"]["gamma"]:
        notes.insert(
            0,
            "指定誤差の範囲で両測定に適合する物性はありません。測定値と校正条件を確認してください。",
        )
    if p["observation"] == "manual":
        notes.insert(
            0,
            "手入力した測定は物性の絞り込みに使います。流れ場と収支は入力した公称物性による予測です。",
        )
    report = {
        "dim": 3,
        "method": "KASUMI 連成衝撃・区間計算と波面追跡",
        "scope": "無次元の平面波・横せん断・滑り・変形固体。z 方向に一様です。曲面、砕波、再衝突、一般の三次元乱流は対象外です。",
        "fields": FIELDS,
        "frames": times,
        "metrics": metrics,
        "checks": checks,
        "curves": curves(r, q),
        "notes": notes,
        "impact": encode(payload, False),
    }
    return r, report, encode(payload, True)


def grids(p, r, report):
    for name, t in [("fields.npz", mid(r.finish)), *report["frames"]]:
        with precision(working_bits(r.bits)):
            arr = samples(p, r, t, name == "fields.npz")
        yield name, arr


def run(p, folder, progress):
    progress(0.04, "二つの界面の波と加熱の区間を求めています")
    r, report, exact = results(p)
    (folder / "impact-intervals.json").write_text(
        json.dumps(exact, ensure_ascii=False, allow_nan=False, indent=2) + "\n",
        encoding="utf-8",
    )
    for j, (name, fields) in enumerate(grids(p, r, report)):
        if j == 0:
            with (folder / "impact.vtk").open("wb") as stream:
                vtk(stream, fields)
        if j % 4 == 0:
            progress(
                0.5 + 0.45 * j / len(report["frames"]), "波面位置と断面を保存しています"
            )
        np.savez_compressed(folder / name, **fields)
    return report


def equal(actual, expected):
    # Preserve integer, boolean, negative zero and floating point distinctions.
    def canonical(data):
        return json.dumps(data, sort_keys=True, allow_nan=False)

    return canonical(actual) == canonical(expected)


def replay(p, folder, report):
    """Ignore the saved solver output as input, including purported bounds."""
    r, expected, exact = results(p)
    expected["primary"] = next(m for m in expected["metrics"] if m[0] == "measured")
    actual = {
        k: v for k, v in report.items() if k not in ("axes", "quality", "elapsed")
    }
    if not equal(actual, expected) or not equal(
        json.loads((folder / "impact-intervals.json").read_text(encoding="utf-8")),
        exact,
    ):
        raise ValueError(
            "連成衝撃の区間、表示値、または検査内容が再計算と一致しません。"
        )
    for name, fields in grids(p, r, expected):
        with np.load(folder / name, allow_pickle=False) as data:
            if sorted(data.files) != sorted(fields):
                raise ValueError(f"{name} の物理量が一致しません。")
            for key, ref in fields.items():
                arr = data[key]
                if arr.dtype != ref.dtype or not np.array_equal(arr, ref):
                    raise ValueError(f"{name} の {key} が再計算と一致しません。")
        if name == "fields.npz":
            stream = io.BytesIO()
            vtk(stream, fields)
            if stream.getvalue() != (folder / "impact.vtk").read_bytes():
                raise ValueError("VTK の断面が再計算と一致しません。")
    for name, headers, rows in [
        ("metrics", ["id", "name", "unit", "value"], expected["metrics"]),
        (
            "checks",
            ["name", "value", "test", "limit", "unit", "passed"],
            [
                [a, v, op, b, u, v <= b if op == "<=" else v >= b]
                for a, v, op, b, u in expected["checks"]
            ],
        ),
    ]:
        out = io.StringIO()
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(headers)
        writer.writerows(rows)
        if (
            out.getvalue().encode("utf-8-sig")
            != (folder / (name + ".csv")).read_bytes()
        ):
            raise ValueError(f"{name}.csv が再計算と一致しません。")
