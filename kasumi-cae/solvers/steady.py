"""SI inputs for the three stationary KASUMI workspaces."""

from __future__ import annotations

SHAPES = {
    "circle": "円柱 · 2D",
    "plate": "傾斜板 · 2D",
    "profile": "輪郭 CSV · 2D",
    "sphere": "球 · 3D",
    "cuboid": "直方体 · 3D",
    "solid": "STEP / STL / OBJ · 3D",
}
PIPES = {
    "channel": "平行平板 · 2D",
    "round": "円管 · 3D",
    "duct": "矩形管 · 3D",
    "annular": "二重管 · 3D",
}
# Order of items is also used in the inspector.
SPECS = {}
for key, title, subtitle, description, choices, shape, primary, default in [
    (
        "aero",
        "物体に働く力",
        "外部流・抗力・揚力",
        "直線流路に固定した物体の流体力と圧力、粘性の寄与を調べます。",
        SHAPES,
        "circle",
        "cd",
        "speed",
    ),
    (
        "pipe",
        "配管の圧力損失",
        "流量・摩擦・動力",
        "平均速度を指定し、断面圧力差と送液に必要な水動力を理論解と比較します。",
        PIPES,
        "round",
        "dp",
        "pressure",
    ),
    (
        "thermal",
        "流れと伝熱",
        "熱負荷・混合温度",
        "補正した流量で熱を移流し、熱源と温度境界、入出口の熱収支を照合します。",
        {**SHAPES, **PIPES},
        "circle",
        "heat",
        "temperature",
    ),
]:
    pipe = key == "pipe"
    params = [
        ["shape", "対象", "", shape, choices, None, None, "形状"],
        ["length", "流路長さ", "m", 0.2 if pipe else 2.2, 0.0001, 1e4, 0.01, "形状"],
        [
            "height",
            "内径" if pipe else "流路高さ",
            "m",
            0.10 if pipe else 0.41,
            0.0001,
            1e3,
            0.01,
            "形状",
        ],
        ["width", "奥行", "m", 0.10 if pipe else 0.41, 0.0001, 1e3, 0.01, "形状"],
        ["bore", "内筒直径", "m", 0.04, 0.00001, 100.0, 0.001, "形状"],
    ]
    if not pipe:
        params.extend(
            [
                ["size", "物体寸法", "m", 0.1, 1.0e-6, 1.0e3, 0.01, "配置"],
                ["thickness", "厚さ", "m", 0.027, 1.0e-6, 1.0e3, 0.001, "配置"],
                ["span", "物体の奥行", "m", 0.11, 1.0e-6, 1.0e3, 0.01, "配置"],
                ["cx", "中心 x", "m", 0.2, 0.0, 1.0e4, 0.01, "配置"],
                ["cy", "中心 y", "m", 0.2, 0.0, 1.0e3, 0.01, "配置"],
                ["cz", "中心 z", "m", 0.205, 0.0, 1.0e3, 0.01, "配置"],
                ["angle", "面内回転", "°", 0.0, -180.0, 180.0, 1.0, "配置"],
                ["pitch", "y 軸周り", "°", 0.0, -180.0, 180.0, 1.0, "配置"],
            ]
        )
    params.extend(
        [
            [
                "speed",
                "平均流速",
                "m/s",
                0.02 if pipe else 0.2,
                1.0e-7,
                1.0e3,
                0.01,
                "流体",
            ],
            [
                "rho",
                "密度",
                "kg/m³",
                1000.0 if pipe else 1.0,
                1.0e-4,
                5.0e4,
                0.1,
                "流体",
            ],
            [
                "nu",
                "動粘度",
                "m²/s",
                0.0001 if pipe else 0.001,
                1.0e-10,
                1.0e2,
                0.00001,
                "流体",
            ],
        ]
    )
    if key == "thermal":
        params.extend(
            [
                [
                    "heating",
                    "熱境界",
                    "",
                    "body",
                    {
                        "body": "物体を一定温度に保持",
                        "wall": "流路壁を加熱・冷却",
                        "flux": "流路壁に一様な熱流束",
                        "developed": "粘性発熱の解析解",
                    },
                    None,
                    None,
                    "熱条件",
                ],
                ["Tin", "入口温度", "K", 300.0, 1.0, 5000.0, 1.0, "熱条件"],
                ["Tw", "設定温度", "K", 325.0, 1.0, 5000.0, 1.0, "熱条件"],
                [
                    "heat_flux",
                    "壁から流入",
                    "W/m²",
                    500.0,
                    -1.0e9,
                    1.0e9,
                    10.0,
                    "熱条件",
                ],
                ["generation", "体積発熱", "W/m³", 0.0, -1.0e12, 1.0e12, 1.0, "熱条件"],
                ["cp", "比熱", "J/(kg·K)", 1000.0, 0.01, 1.0e5, 1.0, "熱条件"],
                [
                    "conductivity",
                    "熱伝導率",
                    "W/(m·K)",
                    1.0,
                    1.0e-6,
                    1.0e4,
                    0.01,
                    "熱条件",
                ],
                [
                    "viscous",
                    "粘性発熱",
                    "",
                    "on",
                    {"on": "含める", "off": "含めない"},
                    None,
                    None,
                    "熱条件",
                ],
                [
                    "stabilization",
                    "安定化",
                    "",
                    "supg",
                    {"supg": "SUPG", "none": "なし"},
                    None,
                    None,
                    "熱条件",
                ],
            ]
        )
    params.extend(
        [
            [
                "resolution",
                "高さ方向の分割目安",
                "",
                5 if pipe else 8,
                3,
                40,
                1,
                "計算",
            ],
            ["surface_refine", "物体面の分割倍率", "倍", 1.0, 1.0, 5.0, 0.25, "計算"],
            ["edge_refine", "立体の稜線の分割倍率", "倍", 1.0, 1.0, 5.0, 0.25, "計算"],
            ["levels", "一様細分化", "", 0, 0, 3, 1, "計算"],
            [
                "linear",
                "線形解法",
                "",
                "auto",
                {"auto": "自動", "schur": "圧力 Schur · GMRES", "direct": "連立直接法"},
                None,
                None,
                "計算",
            ],
        ]
    )
    SPECS[key] = {
        "id": key,
        "title": title,
        "subtitle": subtitle,
        "description": description,
        "parameters": params,
        "refine": "resolution",
        "primary": primary,
        "default_field": default,
    }

SPECS["aero"]["presets"] = [
    {"name": "円柱の基準試験 · Re 20", "values": {"resolution": 5, "levels": 1}},
    {
        "name": "傾斜板 · 15°",
        "values": {
            "shape": "plate",
            "angle": 15.0,
            "size": 0.16,
            "cx": 0.52,
            "cy": 0.205,
            "speed": 0.09,
        },
    },
    {
        "name": "流路の球 · 3D",
        "values": {
            "shape": "sphere",
            "length": 1.0,
            "speed": 0.04,
            "cx": 0.35,
            "cy": 0.205,
            "resolution": 4,
            "surface_refine": 2.0,
        },
    },
    {
        "name": "角柱 · 3D · 稜線細分",
        "values": {
            "shape": "cuboid",
            "length": 1.0,
            "speed": 0.04,
            "cx": 0.33,
            "cy": 0.205,
            "angle": 20.0,
            "thickness": 0.055,
            "resolution": 4,
            "surface_refine": 1.5,
            "edge_refine": 3.0,
        },
    },
    {"name": "断面の読込み", "values": {"shape": "profile", "cx": 0.4, "speed": 0.10}},
    {
        "name": "立体の読込み",
        "values": {
            "shape": "solid",
            "cx": 0.35,
            "cy": 0.205,
            "length": 1.0,
            "speed": 0.03,
            "resolution": 4,
        },
    },
    {
        "name": "球の粗格子比較 · 3D",
        "values": {
            "shape": "sphere",
            "length": 1.0,
            "speed": 0.04,
            "cx": 0.35,
            "cy": 0.205,
            "resolution": 4,
        },
    },
    {
        "name": "角柱の粗格子比較 · 3D",
        "values": {
            "shape": "cuboid",
            "length": 1.0,
            "speed": 0.04,
            "cx": 0.33,
            "cy": 0.205,
            "angle": 20.0,
            "thickness": 0.055,
            "resolution": 4,
        },
    },
]
SPECS["pipe"]["presets"] = [
    {"name": "円管 · 層流", "values": {}},
    {
        "name": "平行平板",
        "values": {"shape": "channel", "length": 0.45, "resolution": 10},
    },
    {"name": "正方形ダクト", "values": {"shape": "duct", "resolution": 5}},
    {"name": "同心二重管", "values": {"shape": "annular", "resolution": 4}},
]
SPECS["thermal"]["presets"] = [
    {"name": "加熱円柱", "values": {"resolution": 5, "levels": 1}},
    {
        "name": "加熱平板",
        "values": {"shape": "channel", "heating": "wall", "speed": 0.03},
    },
    {
        "name": "円管の熱流束",
        "values": {
            "shape": "round",
            "height": 0.1,
            "length": 0.2,
            "heating": "flux",
            "speed": 0.02,
            "nu": 0.0001,
            "rho": 1000.0,
            "cp": 200.0,
            "conductivity": 25.0,
            "resolution": 5,
        },
    },
    {
        "name": "粘性発熱の検証",
        "values": {
            "shape": "channel",
            "length": 0.52,
            "height": 0.2,
            "speed": 1.0,
            "rho": 1000.0,
            "nu": 0.01,
            "cp": 100.0,
            "conductivity": 10.0,
            "heating": "developed",
        },
    },
]


def validate(key, p):
    from .geometry import THREE

    kind = p["shape"]
    if p["linear"] == "direct" and kind in THREE:
        raise ValueError(
            "三次元の連立直接法はメモリ消費が大きいため、圧力 Schur か自動を選んでください。"
        )
    if key == "thermal" and p["heating"] == "body" and kind in PIPES:
        raise ValueError("物体を選択するか、熱境界を流路壁に切り替えてください。")
    if key == "thermal" and p["heating"] == "developed" and kind != "channel":
        raise ValueError("粘性発熱の解析解には平行平板を選択してください。")
    if (
        key == "thermal"
        and p["heating"] == "developed"
        and (p.get("generation") != 0 or p.get("viscous") != "on")
    ):
        raise ValueError(
            "粘性発熱の解析解では、体積発熱を 0、粘性発熱を「含める」にしてください。"
        )


def physical(p, progress=lambda *_: None, thermal=False):
    from .geometry import channel
    from .heat import Heat
    from .laminar import Flow

    progress(0.04, "流路と境界を作成")
    c = channel(p, p["levels"])
    g = c.grid
    progress(0.13, f"曲面格子を検査　{g.m:,} 要素")
    re = p["speed"] * p["height"] / p["nu"]
    flow = Flow(g, c.inlet, re, c.area)
    flow.solve(lambda a, b: progress(0.14 + 0.62 * a, b), method=p["linear"])
    heat = None
    if thermal:
        progress(0.77, "温度と熱流束を計算")
        heat = Heat(flow, p)
    return flow, c, heat


def solve(key, p, folder, progress):
    from .steady_report import report

    validate(key, p)
    flow, c, heat = physical(p, progress, key == "thermal")
    return report(key, flow, c, p, folder, progress, heat)
