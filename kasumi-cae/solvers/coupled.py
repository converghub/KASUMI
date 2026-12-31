"""Three-dimensional, reference-grid gas, water and elastic solid experiment."""

SHAPE = "形状"
LOAD = "気体の入射波と渦"
BODY = "水面と変形固体"
METHOD = "格子と連立解法"

SPEC = {
    "id": "coupled",
    "title": "水面と弾性体を通る衝撃",
    "subtitle": "同じ格子で追う三相の運動・五つの加熱・誤差上限",
    "description": (
        "気体中の渦に向かって右から衝撃荷重が進みます。水面と固体が互いに力を及ぼす"
        "三次元の微小変形モデルです。入射波は列ごとに指定します。時間 0〜0.5、全量は無次元です。"
    ),
    "parameters": [
        [
            "shape",
            "物体",
            "",
            "sphere",
            {"sphere": "球", "cuboid": "直方体", "solid": "立体の読込み"},
            None,
            None,
            SHAPE,
        ],
        ["size", "最大幅", "D", 0.46, 0.12, 0.84, 0.01, SHAPE],
        ["thickness", "高さ", "H", 0.35, 0.1, 0.84, 0.01, SHAPE],
        ["span", "奥行き", "W", 0.42, 0.1, 0.84, 0.01, SHAPE],
        ["angle", "正面の回転角", "°", 0.0, -180.0, 180.0, 1.0, SHAPE],
        ["pitch", "奥行き方向の傾き", "°", 0.0, -90.0, 90.0, 1.0, SHAPE],
        ["cx", "中心 x", "1", 1.29, 0.05, 1.95, 0.01, SHAPE],
        ["cy", "中心 y", "1", 0.44, 0.05, 0.95, 0.01, SHAPE],
        ["cz", "中心 z", "1", 0.5, 0.05, 0.95, 0.01, SHAPE],
        ["fill", "初期水位（格子面へ丸め）", "1", 0.5, 0.2, 0.7, 0.01, BODY],
        ["density", "固体の密度比（気体基準）", "ρ", 2, 1, 32, 1, BODY],
        ["modulus", "固体のせん断弾性率", "μ", 6, 1, 64, 1, BODY],
        ["slip", "固体界面の摩擦係数", "1", 0.125, 0.0, 2.0, 0.005, BODY],
        ["drag", "気液間の抵抗係数", "1", 0.25, 0.0, 2.0, 0.01, BODY],
        ["shock_mach", "基準の相対法線マッハ数", "Q", 1.025, 1.01, 1.6, 0.005, LOAD],
        ["swirl", "渦の強さ（符号付き）", "1", 0.02, -0.18, 0.18, 0.005, LOAD],
        ["bend", "入射位置の湾曲幅", "1", 0.0625, 0.0, 0.25, 0.0025, LOAD],
        ["grid", "高さ方向の格子数", "N", 12, 6, 24, 1, METHOD],
        ["steps", "時間分割数", "1", 96, 8, 512, 1, METHOD],
        ["iterations", "各時刻の反復上限", "1", 20, 1, 100, 1, METHOD],
        ["digits", "反復の相対精度（桁）", "1", 10, 2, 13, 1, METHOD],
        [
            "load_rule",
            "照射の面積積分",
            "",
            "center",
            {"center": "中央の1点", "four": "4分割の中心"},
            None,
            None,
            METHOD,
        ],
    ],
    "presets": [
        {"name": "水面をまたぐ球と気体渦", "values": {}},
        {
            "name": "傾いた弾性板に入射",
            "values": {
                "shape": "cuboid",
                "size": 0.62,
                "thickness": 0.25,
                "span": 0.56,
                "angle": -24.0,
                "pitch": 12.0,
                "cy": 0.48,
                "load_rule": "four",
            },
        },
        {"name": "任意形状の立体を置く", "values": {"shape": "solid", "size": 0.55}},
        {"name": "対照計算 · 渦を止める", "values": {"swirl": 0.0}},
        {"name": "反復を1回で止める", "values": {"iterations": 1}},
        {
            "name": "強い入射 · 線形化の限界を確認",
            "values": {"shock_mach": 1.125, "swirl": 0.065},
        },
    ],
    "refine": "grid",
    "primary": "total",
    "default_field": "overview",
}


def validate(p):
    if p["grid"] ** 3 * p["steps"] > 2_600_000:
        raise ValueError(
            "格子点と時間分割の積が上限を超えます。格子か時間分割を減らしてください。"
        )
    if p["shape"] == "sphere":
        half = p["size"] / 2
        if any(
            min(x, end - x) <= half
            for x, end in zip((p["cx"], p["cy"], p["cz"]), (2, 1, 1), strict=True)
        ):
            raise ValueError("球が水槽の壁に触れます。中心か直径を調整してください。")


def solve(p, folder, progress):
    from .coupled_report import run

    return run(p, folder, progress)
