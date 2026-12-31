"""Report and independent replay of the moving circular-strip ledger."""

import csv
import io
import json
import math

import numpy as np

from .arc import SPEC
from .arc_core import CHANNELS, DEFECTS, TOLERANCE, evaluate
from .arc_fields import FIELDS, frames, samples, vtk
from .arc_material import certificate
from .arc_survey import survey
from .arc_survey_lean import survey_certificate
from .impact_core import value
from .impact_interval import precision
from .impact_report import directed, encode, equal, metric, printed
from .survey_exchange import measurements, recovery_csv
from .survey_inverse import LAYOUTS

LABELS = {
    "total_center": "五項合計の識別区間の中点",
    "total_radius": "五項合計の保存中点の絶対誤差上限",
    "total_lower": "五項合計の下限（端点を除く）",
    "total_upper": "五項合計の上限（端点を除く）",
    "shock_center": "衝撃加熱の識別区間の中点",
    "shock_radius": "衝撃加熱の保存中点の絶対誤差上限",
    "shock_lower": "衝撃加熱の下限（端点を除く）",
    "shock_upper": "衝撃加熱の上限（端点を除く）",
    "work_center": "圧縮仕事の識別区間の中点",
    "work_radius": "圧縮仕事の保存中点の絶対誤差上限",
    "work_lower": "圧縮仕事の下限（端点を除く）",
    "work_upper": "圧縮仕事の上限（端点を除く）",
    "width": "識別区間の全幅",
    "radius": "丸め前の中点の最悪絶対誤差上限",
    "shock": "衝撃加熱（指定した仮定）",
    "drag": "成分間の抵抗加熱",
    "viscous": "液体の粘性加熱",
    "solid": "固体の粘性加熱",
    "slip": "液固面の滑り加熱",
    "total": "五項合計（指定した仮定）",
    "work": "圧縮仕事（指定した仮定）",
    "initial": "初期の内部エネルギー",
    "final": "終了時の内部エネルギー",
    "storage": "内部エネルギー変化",
    "exterior": "全境界からの正味流出",
    "axial": "移動する両端からの正味流出",
    "top": "上面からの熱流出",
    "work_reduction": "曲面下の圧力補正による仕事の減少",
    "gas_shock": "気体の衝撃加熱",
    "liquid_shock": "液体全体の衝撃加熱",
    "lower_shock": "うち円弧下の液体",
    "layer_shock": "うち滑り面側の液層",
    "solid_shock": "固体の衝撃加熱（指定した仮定）",
    "reference": "固体の衝撃加熱（標準状態式での参考値）",
    "reference_total": "五項合計（標準状態式での参考値）",
    "exposure": "固体の衝撃面積と観測時間の積（二成分計）",
    "rate": "仮定した固体の衝撃加熱率（1成分）",
    "reference_rate": "標準状態式の固体衝撃加熱率（1成分）",
    "mechanical_cap": "力学条件による加熱率の上限（1成分）",
    "thermal_cap": "熱力学条件による加熱率の上限（1成分）",
    "cap": "両条件を満たす加熱率の上限（1成分）",
    "D": "波面の移動速度",
    "mach": "気体中心での流れのマッハ数",
    "shock_mach": "衝撃波に対する法線マッハ数",
    "curl": "中心の入射渦度 z",
    "curl_post": "中心の通過後の渦度 z",
    "jump": "衝撃面での圧力上昇",
    "gap": "円弧での気体と液体の圧力差",
    "J": "圧縮後の固体の体積比",
    "capillary_impulse": "表面張力による力積 y（二成分計）",
    "capillary_power": "静止した円弧の仕事率",
    "entropy_plus": "＋成分のエントロピー生成",
    "entropy_minus": "−成分のエントロピー生成",
    "entropy": "エントロピー生成の合計",
    "horizon": "選択した固体の強楕円性を保証する時間幅の下限",
    "unit_horizon": "基準材で保証できる時間幅の下限",
    "weight": "選択した補強係数 w",
    "transverse_stiffness": "選択した固体の横せん断試験剛性 2wk",
    "certified_weight": "全期間補強の十分な係数 w（上限側へ丸め）",
    "certified_margin": "全期間補強での変形に対する強楕円性の下限",
    "certified_mixed_margin": "全期間補強での変形とエントロピーに対する強楕円性の下限",
    "viscous_limit": "固体の粘性がゼロになる時刻の下限",
}
DETAILS = {
    **LABELS,
    **{k: v + "の照合残差" for k, v in DEFECTS.items()},
    "x_minus": "移動する上流端からの流出",
    "x_plus": "移動する下流端からの流出",
    "z_minus": "奥行き負側の面からの流出",
    "z_plus": "奥行き正側の面からの流出",
    "bottom": "底面からの熱流出",
    **{
        f"entropy_{part}_{stream}": f"{sign}成分の{place}でのエントロピー生成"
        for part, place in (("bulk", "内部"), ("shock", "衝撃面"), ("slip", "滑り面"))
        for stream, sign in (("plus", "＋"), ("minus", "−"))
    },
}


def curves(p, q):
    """Plot samples only. The integral calculations do not use these curves."""
    duration = p["duration"]
    nu, k = p["nu"], p["stiffness"]
    labels = {
        "total": "五項合計（仮定）",
        "total_center": "五項合計の中点",
        "radius": "識別区間の半幅",
        **{key: LABELS[key] for key in CHANNELS},
        "work": LABELS["work"],
    }
    values = {key: float(q[key].mid) for key in labels}
    series = {key: [] for key in labels}
    for j in range(81):
        fraction = j / 80
        t = duration * fraction
        data = {key: v * fraction for key, v in values.items()}
        if 0 < j < 80:
            drag = values["drag"] * (math.expm1(-2 * t) / math.expm1(-2 * duration))
            solid = data["solid"] * ((nu - k * t / 2) / (nu - k * duration / 2))
            for key in ("total", "total_center"):
                data[key] += (drag - data["drag"]) + (solid - data["solid"])
            data["drag"], data["solid"] = drag, solid
        for key in labels:
            series[key].append([t, data[key]])
    return [
        {
            "title": "累積量 · " + label,
            "x": "時刻",
            "y": "無次元量",
            "data": series[key],
        }
        for key, label in labels.items()
    ]


def _checks(q, state, within, certified):
    checks = [
        [
            label + "の照合残差上限",
            directed(q[key].hi, True),
            "<=",
            float(TOLERANCE),
            "",
        ]
        for key, label in DEFECTS.items()
    ]
    tests = [
        ("五つの加熱がすべて正", all(q[k].lo > 0 for k in CHANNELS)),
        ("入射音速と変形後の体積比が正", min(state["sound_min"].lo, state["J"].lo) > 0),
        ("圧力補正で仕事が減少", q["work_reduction"].lo > 0),
        (
            "仮定した加熱率と標準式が開区間の内部",
            all(
                0 < state[k].lo and state[k].hi < state["cap"].lo
                for k in ("rate", "reference_rate")
            ),
        ),
        (
            "各成分の体積・衝撃・滑りのエントロピー生成が正",
            all(
                q[f"entropy_{part}_{stream}"].lo > 0
                for part in ("bulk", "shock", "slip")
                for stream in ("plus", "minus")
            ),
        ),
        ("観測期間全体で強楕円性の十分条件を満たす", within),
    ]
    if certified:
        tests.extend(
            [
                (
                    "補強設計の下限以上の係数を使用",
                    state["weight"].lo >= state["certified_weight"].hi > 0,
                ),
                (
                    "変形とエントロピーの混合強楕円性の下限が正",
                    min(
                        state["certified_margin"].lo, state["certified_mixed_margin"].lo
                    )
                    > 0,
                ),
            ]
        )
    return checks + [[label, int(ok), ">=", 1, ""] for label, ok in tests]


def _notes(state, q, within, certified):
    notes = [
        "衝撃波とともに動く観測域で、二成分を合算します。全境界の正味流出と内部エネルギー変化の和が、圧縮仕事と五つの加熱の和に一致します。",
        "円弧下の液体は気体と有効圧力・温度が共通です。表面張力による圧力差は圧縮仕事を減らします。静止した円弧では発熱しません。",
        "固体の状態式を波面前後の各状態の近傍で標準の硬化気体式と一致する安定な候補に限ります。指定した発熱比を変えても圧力・温度は同じで、衝撃加熱の増加分だけ圧縮仕事が減ります。",
        "識別区間の両端は達成されません。下限と上限の表示値は外側へ丸めています。中点は最悪絶対誤差を最小にします。保存した中点の誤差上限には十進表記と倍精度への丸めを含めます。",
        "液層と固体は滑り面で成分ごとに等温です。衝撃、粘性、抵抗、成分間の熱交換と熱伝導を含めてエントロピー生成を評価します。",
        "計算は保存した正規化十進入力に対する外向き区間評価です。Lean の検査対象は実数モデルの定理です。グラフ・断面・VTK は表示用の標本です。",
        "連続体の収支は解析積分で求めます。別に同じ熱負荷を受ける二成分の比較計算を解き、空間・時間・反復の誤差を分離します。断面の表示分割数は両方の計算から独立です。",
    ]
    if certified:
        notes.append(
            "全期間補強は 0 < t < ν/k で変形とエントロピーに関する強楕円性を保証します。t = ν/k の表示は固体の粘性がゼロになる極限値です。"
        )
    else:
        notes.append(
            "基準材は補強係数 w = 1 を使います。全期間補強の係数と強楕円性の下限は、補強設計を切り替えた場合の参考値です。"
        )
    notes.append(
        "補強係数を変えると横せん断試験の剛性が変わります。観測した変形上の弾性エネルギー、応力、五つの加熱は共通です。"
    )
    notes.append(
        "arc-material.lean は補強係数と保証期間、混合強楕円性の下限などを検査するための証明書です。保存時の再計算とは別に Lean で検査できます。"
    )
    notes.append(
        "arc-survey.lean は測定表の格子と理想復元、各測定が誤差内にあるときの復元上限を検査します。測定器自体の正確さや復元後の表示丸めは保証の範囲外です。"
    )
    if float(state["ratio"].mid) == 1 or float(state["gas_ratio"].mid) == 1:
        notes.insert(
            0,
            "圧縮が微小なため断面の倍精度表示では一部の密度変化を区別できません。区間記録の有理数端点で確認してください。",
        )
    if float(q["solid_shock"].mid) == 0 or float(state["rate"].mid) == 0:
        notes.insert(
            0,
            "固体の衝撃加熱は正ですが、倍精度へ丸めるとゼロになる量があります。区間記録の有理数端点で確認してください。",
        )
    if state["gap"].hi >= state["pressure"].lo:
        notes.insert(
            0,
            "円弧下の初期圧力はゼロ以下です。圧力定数を加えた有効圧力は正です。キャビテーションや相変化は扱いません。",
        )
    if not within:
        notes.insert(
            0,
            "観測時間が固体の強楕円性を保証できる時間幅を超えています。熱収支は有効です。十分条件の範囲を超えた後の材料安定性は未確認です。",
        )
    return notes


def results(p):
    """The exact file preserves rational endpoints. The report rounds out."""
    try:
        state, q, bits = evaluate(p)
        with precision(bits):
            saved = {
                key: printed(q[key + "_center"], q["radius"])
                for key in ("shock", "total", "work")
            }
            within = value(p["duration"]).hi <= state["horizon"].lo
            certified = p["reinforcement"] == "certified"
            payload = {
                "format": "kasumi-arc-1",
                "interval_bits": bits,
                "arc_series_terms": bits // 2,
                "atan_series_terms": bits // 4 + 2 if p["curl"] else 0,
                "inputs": {k: value(v) for k, v in p.items() if k != "reinforcement"},
                "reinforcement": p["reinforcement"],
                "within_horizon": within,
                "open_intervals": ["shock", "total", "work"],
                "state": state,
                "budget": q,
                "printed": saved,
                "survey": survey(p, state, q, bits),
            }
            cells = (
                state
                | q
                | {k + "_radius": result["radius"] for k, result in saved.items()}
            )
            report = {
                "dim": 3,
                "method": "KASUMI 円弧界面と三相衝撃の区間解析",
                "scope": "無次元の二成分三相流です。平面衝撃波と静止した円筒面、横せん断、滑り、補強固体を扱います。任意形状の界面、砕波、再衝突、一般の三次元乱流は範囲外です。",
                "fields": FIELDS,
                "frames": frames(p),
                "metrics": [metric(k, label, cells[k]) for k, label in LABELS.items()],
                "checks": _checks(q, state, within, certified),
                "curves": curves(p, q),
                "notes": _notes(state, q, within, certified),
                "arc": encode(payload, False),
            }
            return report, encode(payload, True)
    except OverflowError as exc:
        raise ValueError(
            "区間または表示値が保存可能な範囲を超えています。物性を確認してください。"
        ) from exc


def _csv(headers, rows):
    out = io.StringIO()
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(headers)
    writer.writerows(rows)
    return out.getvalue().encode("utf-8-sig")


def _records(report, exact):
    budget = report["arc"]["budget"]
    study = report["arc"]["survey"]
    return {
        **{
            f"arc-{mode}.csv": measurements(
                mode, exact["inputs"]["duration"][0], study["signals"]
            )
            for mode in LAYOUTS
        },
        **{
            f"arc-{mode}-recovery.csv": recovery_csv(
                study["recovery"][mode],
                exact["inputs"]["duration"][0],
                mode,
                study["grid"],
            )
            for mode in LAYOUTS
        },
        "arc-material.lean": certificate(report["arc"], exact),
        "arc-survey.lean": survey_certificate(report["arc"], exact),
        "arc-intervals.json": (
            json.dumps(exact, ensure_ascii=False, allow_nan=False, indent=2) + "\n"
        ).encode(),
        "arc-budget.csv": _csv(
            ["id", "name", "lower", "upper"],
            [[k, DETAILS[k], *bounds] for k, bounds in budget.items()],
        ),
    }


def _grids(p, report):
    yield "fields.npz", samples(p, p["duration"], True)
    for name, t in report["frames"]:
        yield name, samples(p, t, False)


def run(p, folder, progress):
    progress(0.04, "円弧を含む移動域の熱収支と識別区間を計算しています")
    report, exact = results(p)
    for name, data in _records(report, exact).items():
        (folder / name).write_bytes(data)
    for j, (name, fields) in enumerate(_grids(p, report)):
        if name == "fields.npz":
            with (folder / "arc.vtk").open("wb") as stream:
                vtk(stream, fields)
        if j % 4 == 0:
            progress(
                0.2 + 0.75 * j / len(report["frames"]),
                "移動する観測域の断面を保存しています",
            )
        np.savez_compressed(folder / name, **fields)
    return report


def replay(p, folder, report):
    """Rebuild every value and frame from the case, ignoring saved estimates."""
    expected, exact = results(p)
    expected["primary"] = next(
        m for m in expected["metrics"] if m[0] == SPEC["primary"]
    )
    actual = {
        k: v for k, v in report.items() if k not in ("axes", "quality", "elapsed")
    }
    if not equal(actual, expected):
        raise ValueError("円弧界面の収支、識別区間または表示値が再計算と一致しません。")
    files = _records(expected, exact)
    files["metrics.csv"] = _csv(["id", "name", "unit", "value"], expected["metrics"])
    files["checks.csv"] = _csv(
        ["name", "value", "test", "limit", "unit", "passed"],
        [
            [a, v, op, b, u, v <= b if op == "<=" else v >= b]
            for a, v, op, b, u in expected["checks"]
        ],
    )
    for name, data in files.items():
        if (folder / name).read_bytes() != data:
            raise ValueError(f"{name} が再計算と一致しません。")
    if {path.name for path in folder.glob("frame-*.npz")} != {
        name for name, _ in expected["frames"]
    }:
        raise ValueError("断面の時刻列が再計算と一致しません。")
    for name, fields in _grids(p, expected):
        with np.load(folder / name, allow_pickle=False) as data:
            if sorted(data.files) != sorted(fields):
                raise ValueError(f"{name} の物理量が一致しません。")
            for key, ref in fields.items():
                arr = data[key]
                if (
                    arr.dtype != ref.dtype
                    or arr.shape != ref.shape
                    or arr.tobytes() != ref.tobytes()
                ):
                    raise ValueError(f"{name} の {key} が再計算と一致しません。")
        if name == "fields.npz":
            stream = io.BytesIO()
            vtk(stream, fields)
            if stream.getvalue() != (folder / "arc.vtk").read_bytes():
                raise ValueError("円弧界面の VTK が再計算と一致しません。")
