"""Moving control volume through a curved three-phase travelling shock."""

from fractions import Fraction
from math import nextafter

GAS = "入射気体と渦"
MATERIAL = "液層と変形固体の共通物性"
SHEAR = "せん断と固体補強"
GEOMETRY = "円弧界面と移動観測域"
SOLVER = "比較計算と復元に許す絶対誤差"
INFERENCE = "固体の発熱と断面表示"

SPEC = {
    "id": "arc",
    "title": "曲面を横切る三相衝撃",
    "subtitle": "表面張力・変形固体・加熱の識別限界",
    "description": "円弧を横切る衝撃波とともに移動し、五つの加熱と圧縮仕事を追います。同じ圧力・温度からどこまで発熱を絞れるかを調べます。五つの読みから加熱と比較計算の三つの誤差を復元します。全量は無次元です。",
    "parameters": [
        ["mach", "中心の流れのマッハ数", "M", 0.2, 0.0, 1000.0, 0.01, GAS],
        [
            "shock_mach",
            "衝撃波に対する法線マッハ数",
            "N",
            2.0,
            nextafter(1.0, 2.0),
            1000.0,
            0.01,
            GAS,
        ],
        ["gamma", "気体の比熱比", "γ", 1.4, 1.0001, 1000.0, 0.01, GAS],
        ["curl", "中心の入射渦度 z", "Ω", 2.0, -1000.0, 1000.0, 0.1, GAS],
        [
            "variation",
            "入射音速の変動幅",
            "ε",
            0.4,
            0.000001,
            nextafter(1.0, 0.0),
            0.01,
            GAS,
        ],
        ["density", "初期密度（1成分）", "ρ", 2.0, 0.000001, 100000.0, 0.01, MATERIAL],
        ["material_gamma", "比熱比", "γₘ", 3.0, 1.0001, 1000.0, 0.01, MATERIAL],
        ["offset", "圧力定数", "π", 2.0, 0.0, 1000000.0, 0.01, MATERIAL],
        ["capacity", "基準定積比熱", "cv", 1.0, 0.0001, 10000.0, 0.01, MATERIAL],
        [
            "energy",
            "比内部エネルギーの基準値",
            "q",
            0.0,
            -10000.0,
            10000.0,
            0.01,
            MATERIAL,
        ],
        ["alpha", "せん断速度の勾配", "α", 0.5, 0.0001, 100.0, 0.01, SHEAR],
        ["nu", "初期動粘性係数", "ν", 0.4, 0.0001, 100.0, 0.01, SHEAR],
        ["stiffness", "固体の補強剛性", "k", 0.5, 0.0001, 100.0, 0.01, SHEAR],
        [
            "reinforcement",
            "固体の補強設計",
            "",
            "unit",
            {"unit": "基準材（w = 1）", "certified": "全期間補強（0 < t < ν/k）"},
            None,
            None,
            SHEAR,
        ],
        ["slip", "液固面の滑り速度", "V", 0.5, 0.0001, 100.0, 0.01, SHEAR],
        ["drift", "成分間の初期相対速度の半幅", "W", 0.75, 0.0001, 100.0, 0.01, SHEAR],
        ["exchange", "成分間の熱交換係数", "ξ", 0.5, 0.0, 1.0, 0.01, SHEAR],
        ["radius", "円弧の半径", "R", 1.0, 0.001, 100.0, 0.01, GEOMETRY],
        ["tension", "表面張力", "σ", 0.5, 0.000001, 10000.0, 0.01, GEOMETRY],
        ["length", "波面から両端までの距離", "L", 1.0, 0.001, 100.0, 0.01, GEOMETRY],
        [
            "duration",
            "観測時間（ν/k 以下）",
            "T",
            0.05,
            1e-14,
            100.0,
            0.001,
            GEOMETRY,
        ],
        [
            "fraction",
            "仮定する固体衝撃加熱／上限",
            "",
            0.25,
            0.0,
            1.0,
            0.01,
            INFERENCE,
        ],
        ["layers", "各せん断層の空間分割数", "m", 4, 1, 1000000, 1, SOLVER],
        ["steps", "比較計算の時間分割数", "n", 8, 1, 1000000, 1, SOLVER],
        ["sweeps", "各時刻の反復回数", "j", 2, 1, 32, 1, SOLVER],
        ["thermal_noise", "各熱積分の許容誤差", "", 1e-8, 0.0, 1e6, 1e-9, SOLVER],
        ["output_noise", "各比較計算の許容誤差", "", 1e-10, 0.0, 1e6, 1e-11, SOLVER],
        ["resolution", "表示用の空間分割数", "", 32, 16, 96, 1, INFERENCE],
    ],
    "presets": [
        {"name": "円弧と滑り面を横切る衝撃", "values": {}},
        {"name": "同じ観測、異なる固体発熱", "values": {"fraction": 0.75}},
        {
            "name": "低マッハ流と逆向きの渦",
            "values": {
                "mach": 0.001,
                "shock_mach": 1.25,
                "curl": -3.0,
                "radius": 0.7,
                "tension": 0.2,
                "exchange": 0.8,
                "fraction": 0.5,
            },
        },
        {
            "name": "高速流と強い圧縮",
            "values": {
                "mach": 8.0,
                "shock_mach": 6.0,
                "curl": 5.0,
                "material_gamma": 4.4,
                "offset": 12.0,
                "density": 8.0,
                "tension": 1.0,
                "radius": 2.0,
                "stiffness": 1.0,
                "fraction": 0.9,
            },
        },
        {
            "name": "全期間補強で粘性が消える時刻まで追跡",
            "values": {"reinforcement": "certified", "duration": 0.8},
        },
        {
            "name": "誤差の相殺で見えなくなる三項",
            "values": {
                "drift": 0.40732357514069306,
                "thermal_noise": 1e-10,
                "output_noise": 1e-12,
            },
        },
        {
            "name": "大きな時間刻みで反復を一回で停止",
            "values": {
                "reinforcement": "certified",
                "nu": 2.0,
                "duration": 4.0,
                "layers": 1,
                "steps": 1,
                "sweeps": 1,
                "thermal_noise": 1e-9,
                "output_noise": 1e-9,
            },
        },
    ],
    "refine": "resolution",
    "primary": "total_center",
    "default_field": "pressure",
}


def validate(p):
    if p["reinforcement"] not in ("unit", "certified"):
        raise ValueError("固体の補強設計を選んでください。")
    for key, label in (
        ("exchange", "熱交換係数 ξ"),
        ("fraction", "固体の衝撃加熱率と上限の比"),
    ):
        if not 0 < p[key] < 1:
            raise ValueError(f"{label}は 0 より大きく 1 未満の値で指定してください。")
    # Compare the normalized decimal data before any binary multiplication.
    t, k, nu = (Fraction(str(p[i])) for i in ("duration", "stiffness", "nu"))
    if t * k > nu:
        raise ValueError(
            "観測時間 T は ν/k 以下にしてください。固体の粘性が負になる時間を含んでいます。"
        )


def solve(p, folder, progress):
    from .arc_report import run

    return run(p, folder, progress)
