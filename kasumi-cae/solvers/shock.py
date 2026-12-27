"""KASUMI compressible-gas cases, with a lightweight discovery interface."""

import math

SPEC = {
    "id": "shock",
    "title": "衝撃波と圧縮加熱",
    "subtitle": "超音速くさび・衝撃波管・渦干渉",
    "description": "圧力、荷重、波面位置を計算し、等エントロピー圧縮からの超過と数値散逸を別々に追います。",
    "parameters": [
        [
            "case",
            "流れ",
            "",
            "wedge",
            {"wedge": "超音速くさび", "tube": "衝撃波管", "vortex": "垂直衝撃波と渦"},
            None,
            None,
            "解析対象",
        ],
        ["length", "くさび長／領域長", "m", 1.0, 0.001, 100.0, 0.001, "解析対象"],
        ["p0", "上流／管左の静圧", "Pa", 101325.0, 10.0, 1.0e8, 1.0, "気体"],
        ["T0", "上流／管左の静温", "K", 288.15, 10.0, 3000.0, 0.01, "気体"],
        ["gamma", "比熱比", "", 1.4, 1.1, 1.67, 0.01, "気体"],
        ["gas_R", "比気体定数", "J/(kg·K)", 287.05, 10.0, 5000.0, 0.01, "気体"],
        ["mach", "入口マッハ数", "", 2.5, 1.05, 8.0, 0.01, "くさび・渦"],
        ["angle", "くさび半角", "°", 15.0, 0.0, 40.0, 0.1, "くさび・渦"],
        ["sigma", "渦の最大周速／上流音速", "", 0.25, 0.0, 0.5, 0.01, "くさび・渦"],
        ["ratio_p", "圧力比 右／左", "", 0.1, 0.01, 1.0, 0.001, "衝撃波管"],
        ["ratio_rho", "密度比 右／左", "", 0.125, 0.01, 4.0, 0.001, "衝撃波管"],
        ["probe", "中央の圧力計（0 で自動）", "m", 0.0, 0.0, 100.0, 0.001, "衝撃波管"],
        [
            "probe_gap",
            "圧力計の間隔（0 で自動）",
            "m",
            0.0,
            0.0,
            50.0,
            0.001,
            "衝撃波管",
        ],
        [
            "end_time",
            "終了時刻（0 で自動）",
            "s",
            0.0,
            0.0,
            10.0,
            0.000001,
            "衝撃波管・渦",
        ],
        [
            "scheme",
            "空間離散化",
            "",
            "muscl",
            {"muscl": "MUSCL + HLL系", "rusanov": "区分定数 Rusanov"},
            None,
            None,
            "数値計算",
        ],
        ["nx", "長さ方向の分割数", "", 192, 64, 1024, 1, "数値計算"],
    ],
    "presets": [
        {
            "name": "くさび 15°・Mach 2.5",
            "values": {"case": "wedge", "mach": 2.5, "angle": 15.0, "nx": 192},
        },
        {
            "name": "Sod 衝撃波管",
            "values": {"case": "tube", "ratio_p": 0.1, "ratio_rho": 0.125, "nx": 320},
        },
        {
            "name": "Mach 2・渦干渉と対照計算",
            "values": {"case": "vortex", "mach": 2.0, "sigma": 0.25, "nx": 96},
        },
    ],
    "refine": "nx",
    "primary": "heat",
    "default_field": "pressure",
}

_DEFAULTS = {a[0]: a[3] for a in SPEC["parameters"]}
for _preset in SPEC["presets"]:
    _preset["values"] = _DEFAULTS | _preset["values"]


def validate(p):
    params = _DEFAULTS | p
    for key, label, _, _, lo, hi, _, _ in SPEC["parameters"]:
        if isinstance(lo, dict):
            if params[key] not in lo:
                raise ValueError(f"{label}を選んでください。")
        else:
            try:
                value = float(params[key])
            except (TypeError, ValueError):
                raise ValueError(f"{label}には数値を指定してください。") from None
            if not math.isfinite(value) or not lo <= value <= hi:
                raise ValueError(
                    f"{label}は {lo:g} 以上 {hi:g} 以下で指定してください。"
                )
            params[key] = value
    if not params["nx"].is_integer():
        raise ValueError("分割数は整数で指定してください。")
    params["nx"] = int(params["nx"])
    if params["case"] == "vortex" and params["nx"] > 320:
        raise ValueError(
            "渦干渉は対照計算を同時に実行します。分割数を 320 以下にしてください。"
        )
    return params


def solve(p, folder, progress):
    p = validate(p)
    progress(0.01, "気体の状態と境界条件を確認中")
    from .shock_cases import tube, vortex, wedge
    from .shock_report import Output

    report = Output(p, folder, progress)
    {"tube": tube, "wedge": wedge, "vortex": vortex}[p["case"]](report)
    return report.finish()
