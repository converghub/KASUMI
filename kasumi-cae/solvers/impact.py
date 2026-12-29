"""Discovery and entry points for the KASUMI coupled impact experiment."""

INCIDENT = "入射と渦"
GAS = "気体"
LIQUID = "液層"
SOLID = "変形固体"
FILM = "せん断と散逸"
TIME = "観測範囲"
DESIGN = "物性の識別"
ERROR = "数値誤差"


def choice(key, label, default, choices, group):
    return [key, label, "", default, choices, None, None, group]


SPEC = {
    "id": "impact",
    "title": "気液固の連成衝撃",
    "subtitle": "二つの界面・五つの加熱・三つの誤差",
    "description": "伝わる波と戻る波を追い、内部エネルギーを分解します。圧力が同じでも加熱が違う条件を調べられます。全量は無次元です。",
    "parameters": [
        choice(
            "drive",
            "入射の指定",
            "jump",
            {"jump": "圧力上昇量", "mach": "衝撃波マッハ数"},
            INCIDENT,
        ),
        ["jump", "入射圧力上昇", "Δp", 4.0, 0.000001, 1000000.0, 0.01, INCIDENT],
        ["shock_mach", "衝撃波マッハ数", "N", 2.0, 1.000001, 1000.0, 0.01, INCIDENT],
        ["mach", "中心での流れのマッハ数", "M", 0.2, 0.0, 1000.0, 0.01, INCIDENT],
        ["curl", "中心の入射渦度", "Ω", 2.0, -1000.0, 1000.0, 0.1, INCIDENT],
        ["tolerance", "周囲のマッハ数変動幅", "δ", 0.5, 0.001, 10.0, 0.01, INCIDENT],
        ["pressure", "共通初期圧力", "p₀", 1.0, 0.0, 10000.0, 0.01, GAS],
        ["gas_density", "初期密度", "ρg", 2.0, 0.0001, 10000.0, 0.01, GAS],
        ["gamma", "気体の比熱比", "γg", 2.0, 1.0001, 1000.0, 0.01, GAS],
        ["offset", "気体の圧力定数", "πg", 0.0, 0.0, 1000000.0, 0.01, GAS],
        ["energy", "初期比内部エネルギー", "eg", 3.0, -10000.0, 10000.0, 0.01, GAS],
        ["temperature", "初期温度", "θg", 1.0, 0.0001, 10000.0, 0.01, GAS],
        ["depth", "初期厚さ", "D", 1.0, 0.001, 100.0, 0.01, LIQUID],
        ["liquid_gamma", "液体の比熱比", "γℓ", 2.0, 1.0001, 1000.0, 0.01, LIQUID],
        ["liquid_offset", "液体の圧力定数", "πℓ", 0.0, 0.0, 1000000.0, 0.01, LIQUID],
        ["capacity", "基準定積比熱", "cv", 1.0, 0.0001, 10000.0, 0.01, LIQUID],
        choice(
            "receiver",
            "液体密度の指定",
            "ratio",
            {
                "ratio": "インピーダンス比",
                "density": "初期密度",
                "blind": "二物性が同じ圧力を返す密度",
            },
            LIQUID,
        ),
        ["ratio", "液体／気体の波動抵抗比", "k", 1.0, 0.0001, 1000.0, 0.01, LIQUID],
        ["density", "液体の初期密度", "ρℓ", 2.0, 0.000001, 100000.0, 0.01, LIQUID],
        choice(
            "plate",
            "固体の指定",
            "ratio",
            {"ratio": "インピーダンス比", "fixed": "縦波速度と密度"},
            SOLID,
        ),
        [
            "solid_ratio",
            "固体／液体の波動抵抗比",
            "m",
            1.0,
            0.0001,
            1000.0,
            0.01,
            SOLID,
        ],
        ["margin", "縦波と界面の速度差", "c − v", 1.0, 0.0001, 10000.0, 0.01, SOLID],
        ["solid_speed", "縦波速度", "c", 2.0, 0.0001, 10000.0, 0.01, SOLID],
        ["solid_density", "固体の初期密度", "ρs", 2.0, 0.0001, 100000.0, 0.01, SOLID],
        ["shear", "液体のせん断速度", "α", 0.75, 0.0001, 100.0, 0.01, FILM],
        ["slip", "滑り速度の半幅", "V", 0.5, 0.0001, 100.0, 0.01, FILM],
        ["drift", "初期相対速度の半幅", "W", 0.75, 0.0001, 100.0, 0.01, FILM],
        ["nu", "液体の動粘性係数", "ν", 0.1, 0.0001, 100.0, 0.01, FILM],
        ["rate", "固体のせん断速度", "λ", 0.5, 0.0001, 100.0, 0.01, FILM],
        ["damping", "固体の粘性係数／密度", "μ/ρ", 0.1, 0.0001, 100.0, 0.01, FILM],
        ["lead", "入射前の時間幅", "−t₀", 0.5, 0.001, 100.0, 0.01, TIME],
        ["fraction", "反射が戻るまでの観測割合", "η", 0.8, 0.001, 1.0, 0.01, TIME],
        ["pad", "両側の余白", "", 0.5, 0.001, 100.0, 0.01, TIME],
        choice(
            "observation",
            "圧力データ",
            "simulate",
            {"simulate": "計算した圧力を使う", "manual": "測定した値を入力"},
            DESIGN,
        ),
        ["gauge1", "初回の圧力上昇", "x₁", 4.0, 0.0, 1000000000.0, 0.0001, DESIGN],
        ["gauge2", "再測定の圧力上昇", "x₂", 4.5, 0.0, 1000000000.0, 0.0001, DESIGN],
        [
            "alternative",
            "比較する気体の比熱比",
            "γ′",
            4.0,
            1.0001,
            1000.0,
            0.01,
            DESIGN,
        ],
        ["sweep", "再測定の波動抵抗倍率", "u", 1.25, 1.0001, 10.0, 0.01, DESIGN],
        ["noise", "圧力上昇の測定誤差上限", "ε", 0.001, 0.0, 100.0, 0.0001, DESIGN],
        ["sensor_noise", "熱流束の測定誤差上限", "εq", 0.0, 0.0, 100.0, 0.0001, DESIGN],
        ["steps", "抵抗の時間分割数", "Nₜ", 64, 1, 1000000, 1, ERROR],
        ["bands", "波面セルの細分率", "Nₓ", 16, 1, 1000000, 1, ERROR],
        ["front_start", "入射波のセル内位置", "", 0.5, 0.0, 1.0, 0.01, ERROR],
        ["front_end", "固体波のセル内位置", "", 0.5, 0.0, 1.0, 0.01, ERROR],
    ],
    "presets": [
        {"name": "両界面で無反射", "values": {}},
        {
            "name": "同じ圧力、違う加熱",
            "values": {
                "receiver": "blind",
                "gas_density": 1.0,
                "offset": 2.5,
                "jump": 2.0,
                "solid_ratio": 2.0,
                "noise": 0.000001,
                "depth": 3.0,
                "lead": 1.0,
                "mach": 2.0,
                "curl": -3.0,
            },
        },
        {
            "name": "二つの膨張扇",
            "values": {
                "drive": "mach",
                "gamma": 1.4,
                "offset": 0.2,
                "shock_mach": 3.0,
                "liquid_gamma": 3.0,
                "ratio": 0.6,
                "solid_ratio": 0.5,
                "mach": 0.001,
                "curl": 4.0,
            },
        },
        {
            "name": "強い圧縮と反射",
            "values": {
                "drive": "mach",
                "gamma": 1.4,
                "gas_density": 1.0,
                "shock_mach": 6.0,
                "liquid_gamma": 4.4,
                "liquid_offset": 60.0,
                "receiver": "density",
                "density": 12.0,
                "plate": "fixed",
                "solid_speed": 14.0,
                "solid_density": 20.0,
                "mach": 4.0,
                "curl": -5.0,
                "lead": 0.1,
                "depth": 2.0,
            },
        },
    ],
    "refine": "steps",
    "primary": "measured",
    "default_field": "pressure",
}


def validate(p):
    if p["pressure"] + min(p["offset"], p["liquid_offset"]) <= 0:
        raise ValueError(
            "気体と液体それぞれで初期圧力と圧力定数の和を正にしてください。"
        )
    if p["receiver"] == "blind":
        from .impact_core import incident, value

        a = incident({k: value(v) if type(v) is float else v for k, v in p.items()})
        if p["gamma"] == p["alternative"]:
            raise ValueError("共通圧力を調べるには異なる比熱比を指定してください。")
        a.material(value(p["alternative"]))


def solve(p, folder, progress):
    from .impact_report import run

    return run(p, folder, progress)
