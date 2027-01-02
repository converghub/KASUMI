"""Measurements from the original quadrature and SI conversion at export."""

from __future__ import annotations

import csv
from fractions import Fraction
from math import inf, nextafter
from pathlib import Path

import numpy as np

from .certify import archive
from .outlet import backflow
from .views import regular, volume_file

DFG_URL = "https://wwwold.mathematik.tu-dortmund.de/~featflow/en/benchmarks/cfdbenchmarking/flow/dfg_benchmark1_re20.html"
DFG = [5.57953523384, 0.010618948146, 0.11752016697]


def directed(x, up):
    """Round a finite rational outward, including the subnormal range."""
    f = float(x)
    if Fraction(f) < x if up else Fraction(f) > x:
        return nextafter(f, inf if up else -inf)
    return f


def force_bound(p, d, lo, hi):
    factor = (
        Fraction(float(p["rho"]))
        * Fraction(float(p["speed"])) ** 2
        * Fraction(float(p["height"])) ** (d - 1)
    )
    return directed(max(abs(Fraction(lo)), abs(Fraction(hi))) * factor, True)


def save(path, columns, rows):
    with Path(path).open("w", newline="", encoding="utf-8") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(columns)
        w.writerows(rows)


def boundary(flow):
    faces = flow.faces
    g = flow.g
    mean, flux, area = {}, {}, {}
    for name in g.bnodes:
        mean[name] = flux[name] = area[name] = 0.0
    net_kin = 0.0
    impulse = np.zeros(g.d)
    for idx, owner, _, u, rate, lam, _, _, nds in faces.boundary_flux(
        flow.u, flow.f, flow.raw
    ):
        ds = np.linalg.norm(nds, axis=2)
        pressure = flow.p[g.pnodes[owner]] @ lam.T
        for name in g.bnodes:
            k = faces.labels[idx] == name
            mean[name] += np.sum(ds[k] * pressure[k])
            area[name] += np.sum(ds[k])
            flux[name] += rate[k].sum()
        net_kin += 0.5 * np.sum(rate * np.sum(u * u, axis=2))
        impulse += np.sum(rate[:, :, None] * u, axis=(0, 1))
    return (
        {k: q / area[k] for k, q in mean.items()},
        area,
        flux,
        net_kin,
        impulse,
        backflow(flow),
    )


def circle_taps(p, flow):
    g = flow.g
    xy = g.points[g.vtx] * p["height"]
    points = []
    for sign in (-1, 1):
        pt = np.array([p["cx"] + sign * p["size"] / 2, p["cy"]])
        dist = np.linalg.norm(xy - pt, axis=1)
        if dist.min() > 1.0e-9 * p["height"]:
            raise RuntimeError("円柱の前後の圧力点が格子にありません。")
        points.append(flow.p[dist.argmin()])
    return p["rho"] * p["speed"] ** 2 * (points[0] - points[1])


def stats(flow, c, p):
    H, U, rho = p["height"], p["speed"], p["rho"]
    g = flow.g
    f = flow.faces
    d = g.d
    press = rho * U**2
    force = press * H ** (d - 1)
    rate = U * H ** (d - 1)
    mean, area, flux, kin, momentum, back = boundary(flow)
    power = force * U
    traction = np.sum(flow.reactions * flow.u)
    visc = np.sum(flow.u * (flow.visc @ flow.u))
    divp = flow.p @ (flow.grad @ flow.u.T.ravel())
    pdef = abs(traction - visc - kin + divp) / max(
        1.0e-14, abs(traction), abs(visc), abs(kin)
    )
    imbalance = np.linalg.norm(flow.reactions.sum(axis=0) - momentum)
    q = rate * flux["outlet"]
    dp = press * (mean["inlet"] - mean["outlet"])
    return {
        "g": g,
        "f": f,
        "d": d,
        "press": press,
        "force": force,
        "q": q,
        "dp": dp,
        "area": area,
        "flux": flux,
        "kin": kin,
        "visc": visc,
        "traction": traction,
        "pdef": pdef,
        "mom_error": imbalance
        / max(
            np.linalg.norm(momentum),
            np.linalg.norm(flow.reactions[~flow.free]),
            1.0e-14,
        ),
        "power": power,
        "rate": rate,
        "reverse_pct": [
            directed(Fraction(x) * 100 / Fraction(c.area), up)
            for x, up in zip(back, (False, True))
        ],
    }


def certificate_metrics(signed, recovered, p):
    """Convert replayed binary interval endpoints to labelled SI bounds."""
    metrics = []

    def add(code, label, unit, value):
        metrics.append([code, label, unit, float(value)])

    d = len(recovered)
    dim_force = "N/m" if d == 2 else "N"
    norm = np.sqrt(max(0.0, signed["error_squared"][1]))
    add(
        "projection_bound",
        "面流量の重み付き誤差上限",
        "無次元",
        np.nextafter(norm, np.inf),
    )
    # Dimensionless kinetic metric is distinct from mechanical power.
    for side, tag in zip(signed["twice_kinetic"], ("lo", "hi")):
        add(
            "energy_" + tag,
            "面エネルギー差 " + ("下限" if tag == "lo" else "上限"),
            "無次元",
            directed(Fraction(side) / 2, tag == "hi"),
        )
    add(
        "p2_input",
        "面流量の生成誤差 · 最大値の上限",
        "無次元",
        signed["p2_max_input"][1],
    )
    add(
        "p2_actual",
        "適用後の要素流量不釣合い · 最大値の上限",
        "無次元",
        signed["p2_max_cell"][1],
    )
    if recovered:
        for a in "xyz"[:d]:
            for stage, label in [
                ("", "保存面"),
                ("lift_", "差分後"),
                ("p2_", "面積分を含む"),
            ]:
                k = stage + "force_" + a
                lo, hi = signed[k]
                add(
                    k,
                    "射影由来の反力誤差上限 · " + a + " " + label,
                    dim_force,
                    force_bound(p, d, lo, hi),
                )
        for a, value in recovered.items():
            if value["ideal_hex"] is not None:
                add(
                    "ideal_rt_" + a,
                    "理想補正の反力寄与 · " + a,
                    dim_force,
                    value["value"],
                )
    return metrics


def report(key, flow, c, p, folder, progress, heat=None):
    stats0 = stats(flow, c, p)
    g, f, d = [stats0[k] for k in ("g", "f", "d")]
    press, F, q, dp = [stats0[k] for k in ("press", "force", "q", "dp")]
    H, U, rho = p["height"], p["speed"], p["rho"]
    dim_force, dim_heat, dim_rate = (
        ("N/m", "W/m", "m²/s") if d == 2 else ("N", "W", "m³/s")
    )
    metrics, checks, notes = [], [], []
    curves = []

    def add(code, label, unit, value):
        metrics.append([code, label, unit, float(value)])

    def check(label, value, limit, unit=""):
        checks.append([label, float(value), "<=", float(limit), unit])

    def curve(title, x, y, rows):
        curves.append(
            {
                "title": title,
                "x": x,
                "y": y,
                "data": [list(map(float, row)) for row in rows],
            }
        )

    is_body = "body" in g.bnodes
    if is_body:
        pre, shear, surface = flow.traction()
        direct = pre + shear
        weak = flow.force
        coeff = 2 * weak / c.refarea
        if heat is None:
            add("cd", "抗力係数", "", coeff[0])
            add("cl", "揚力係数", "", coeff[1])
            add("fx", "抗力", dim_force, F * weak[0])
        if c.shape == "circle":
            taps = circle_taps(p, flow)
            add("tap", "円柱前後の圧力差", "Pa", taps)
            if (p["length"], H, p["size"], p["cx"], p["cy"], U, p["nu"], rho) == (
                2.2,
                0.41,
                0.1,
                0.2,
                0.2,
                0.2,
                0.001,
                1.0,
            ):
                for code, name, x, ref, limit in zip(
                    ("cd", "cl", "tap"),
                    ("抗力係数", "揚力係数", "圧力差"),
                    [*coeff, taps],
                    DFG,
                    [0.1, 1.0, 0.2],
                ):
                    pct = 100 * abs(x / ref - 1)
                    add("dfg_" + code, "DFG 差 · " + name, "%", pct)
                    check("DFG 基準値との差 · " + name, pct, limit, "%")
                notes.append(
                    "DFG 2D-1 の公開値と比較。許容幅はこの試作で設定した検証目標です。"
                )
        if heat:
            add("fx", "抗力", dim_force, F * weak[0])
        add("fy", "揚力", dim_force, F * weak[1])
        if d == 3:
            add("fz", "横力", dim_force, F * weak[2])
        add("pdrag", "表面積分 · 圧力抗力", dim_force, F * pre[0])
        add("vdrag", "表面積分 · 粘性抗力", dim_force, F * shear[0])
        add("surface_y", "表面積分 · 揚力", dim_force, F * direct[1])
        delta = np.linalg.norm(weak - direct) / max(np.linalg.norm(weak), 1.0e-14)
        check("弱形式と表面積分の力の差", 100 * delta, 5.0, "%")
        add(
            "refarea",
            "係数の基準幅" if d == 2 else "係数の基準面積",
            "m" if d == 2 else "m²",
            c.refarea * H ** (d - 1),
        )
        add(
            "occupied",
            "格子が除いた物体の面積" if d == 2 else "格子が除いた物体の体積",
            "m²" if d == 2 else "m³",
            (c.area * c.extents[0] - g.vol.sum()) * H**d,
        )
        check(
            "CAD と格子の物体体積差" if d == 3 else "輪郭と格子の物体面積差",
            100 * abs((c.area * c.extents[0] - g.vol.sum()) / c.body_volume - 1),
            1.0,
            "%",
        )
        notes.append(
            "力は固定壁の弱形式反力です。表面積分との差は格子依存性の指標です。"
            "基準は流入平均速度と、円・球の投影寸法または外接箱の投影寸法です。"
        )
        table = []
        for xj, pj, ds, tau in surface:
            for x0, p0, n0, t0 in zip(
                xj.reshape(-1, d), pj.ravel(), ds.reshape(-1, d), tau.reshape(-1, d)
            ):
                area = np.linalg.norm(n0)
                table.append(
                    [
                        *(x0 * H),
                        p0 * press,
                        *(n0 / area),
                        *(t0 * press / area),
                        area * H ** (d - 1),
                    ]
                )
        save(
            folder / "surface.csv",
            [
                *[a + "_m" for a in "xyz"[:d]],
                "pressure_Pa",
                *["fluid_n" + a for a in "xyz"[:d]],
                *["viscous_" + a + "_Pa" for a in "xyz"[:d]],
                "area_m2" if d == 3 else "length_m",
            ],
            table,
        )

    if heat is not None:
        metrics[:0] = [
            [
                "heat",
                "物体からの伝熱" if heat.mode == "body" else "壁からの伝熱",
                dim_heat,
                float(heat.heat),
            ],
            ["tout", "出口の混合平均温度", "K", float(heat.outlet)],
            ["hot", "最高節点温度", "K", float(heat.T.max())],
        ]
        add("cold", "最低節点温度", "K", heat.T.min())
        add("qadv", "移流による正味流出", dim_heat, heat.adv)
        add("qentry", "入口の伝導熱流入", dim_heat, heat.qin)
        add("qvol", "内部発熱合計", dim_heat, heat.source)
        add("qvisc", "うち粘性発熱", dim_heat, heat.viscous)
        add("heatdef", "熱収支残差", dim_heat, heat.imbalance)
        add("pe", "ペクレ数 · 高さ基準", "", heat.pe)
        check("温度方程式の相対残差", heat.residual, 1.0e-8)
        check("熱収支の相対残差", abs(heat.imbalance) / heat.scale_q, 1.0e-8)
        if heat.mode == "developed":
            analytical = (
                0.75
                * rho
                * p["nu"]
                * U**2
                / p["conductivity"]
                * (1 - (2 * g.xyq[:, :, 1] - 1) ** 4)
            )
            diff = g.integrate(heat.theta[:, None])[:, :, 0] - analytical
            rms = np.sqrt((g.weights * diff**2).sum() / g.vol.sum())
            check("解析温度との二乗平均平方根誤差", rms, 0.002, "K")
            add("rms", "温度の二乗平均平方根誤差", "K", rms)
            add(
                "wall_exact",
                "理論粘性発熱",
                dim_heat,
                12 * rho * p["nu"] * U * U * p["length"] / H,
            )
            notes.append(
                "発達流の試験では入口に解析温度を与え、入口温度の設定を両壁温度として使います。"
                "粘性発熱を常に含めます。"
            )
        if heat.mode == "body" and p["Tw"] != p["Tin"]:
            h = heat.qbody / (
                (p["Tw"] - p["Tin"]) * stats0["area"]["body"] * H ** (d - 1)
            )
            add("h_in", "入口温度基準の熱伝達率", "W/(m²·K)", h)
            add(
                "nu_in",
                "ヌセルト数 · 入力物体寸法基準",
                "",
                h * p["size"] / p["conductivity"],
            )
        if heat.mode == "wall":
            notes.append(
                "壁温は入口から流路高さの半分までは線形で変化し、その先で設定値に達します。"
            )
        notes.append(
            "流動から熱への片方向の連成。流れの場は温度によって変化しません。"
            "熱量は流体への流入を正とし、壁の値は入口との共有節点を除きます。"
        )
    add("dp", "入口と出口の平均静圧差", "Pa", dp)
    add("flow", "体積流量" if d == 3 else "単位奥行の流量", dim_rate, q)
    add("pump", "差圧 × 流量", dim_heat, dp * q)
    add("re", "レイノルズ数 · 水力直径基準", "", flow.re * c.hydraulic)
    add("dh", "水力直径", "m", H * c.hydraulic)
    if not is_body:
        target = c.resistance * rho * p["nu"] * U * p["length"] / H**2
        add("theory", "理論圧力損失", "Pa", target)
        add("dp_gap", "解析解との差", "%", 100 * abs(dp / target - 1))
        add(
            "darcy",
            "ダルシー摩擦係数",
            "",
            2 * dp * H * c.hydraulic / (p["length"] * press),
        )
        check("圧力損失と層流解析解の差", 100 * abs(dp / target - 1), 1.0, "%")
        notes.append(
            "発達した層流を入口に与え、出入口の圧力を面積平均します。入口損失と継手は含みません。"
        )
    add("cells", "要素数", "", g.m)
    if len(c.mesh_attempts) > 1:
        detail = " → ".join(f"{rate:g} で {cells:,} 要素" for rate, cells in c.mesh_attempts)
        notes.append(
            "要素数の上限内で物体面・稜線の指定を保つため、物体から離れた格子の拡大率を調整しました。"
            + detail
        )
    add("nodes", "二次節点数", "", g.n)
    add("split", "四面体などの局所再分割数", "", g.splits)
    add("iteration", "非線形更新数", "", len(flow.history) - 1)
    add(
        "iters",
        "GMRES 累計" if flow.method == "schur" else "連立直接解の回数",
        "",
        sum(flow.iters),
    )
    add("v_in", "積分した入口速度の規格化係数", "", flow.inlet_scale)
    add(
        "div_old",
        "補正前の流量不釣合い L2",
        dim_rate,
        np.linalg.norm(f.B @ flow.raw) * stats0["rate"],
    )
    add(
        "div_new",
        "補正後の流量不釣合い L2",
        dim_rate,
        np.linalg.norm(f.B @ flow.f) * stats0["rate"],
    )
    add("work", "境界反力の仕事率", dim_heat, stats0["traction"] * stats0["power"])
    add(
        "gradloss",
        "速度勾配の二乗による消散",
        dim_heat,
        stats0["visc"] * stats0["power"],
    )
    check("非線形運動量残差", flow.residual, 2.0e-9)
    check(
        "要素の最大流量残差 / 入口流量", np.max(np.abs(f.B @ flow.f)) / c.area, 1.0e-10
    )
    check("流量収支", abs(q / (stats0["rate"] * c.area) - 1), 1.0e-9)
    reverse_lo, reverse_hi = stats0["reverse_pct"]
    add("reverse_lo", "逆流量 / 指定入口流量 · 下限", "%", reverse_lo)
    add("reverse_hi", "逆流量 / 指定入口流量 · 上限", "%", reverse_hi)
    check("出口の逆流割合 · 上限", reverse_hi, 0.1, "%")
    check("離散運動量収支", stats0["mom_error"], 1.0e-7)
    check("離散仕事率の恒等式", stats0["pdef"], 1.0e-9)
    check("入口速度の規格化による変化", 100 * abs(flow.inlet_scale - 1), 1.0, "%")
    checks.append(
        [
            "要素内の絶対ヤコビアン比下限",
            float(np.nextafter(np.min(g.det_lo / g.det_hi), 0.0)),
            ">=",
            1.0e-4,
            "",
        ]
    )
    curve("非線形残差", "反復", "相対残差", [(row[0], row[1]) for row in flow.history])
    save(
        folder / "history.csv",
        ["iteration", "residual", *["force_" + x for x in "xyz"[:d]]],
        [[it, r, *[F * x for x in vec]] for it, r, *vec in flow.history],
    )

    progress(0.84, "整数で流量と反力の誤差を検査")
    signed, recovered = archive(flow, folder, parameters=p)
    metrics.extend(certificate_metrics(signed, recovered, p))
    if is_body:
        notes.append(
            "理想補正の寄与は、正確な二次要素の面流量から補正した場合の移流反力の一項です。"
            "区間全体が同じ倍精度値に丸まる成分だけ値を表示します。"
        )
        notes.append(
            "射影由来の反力は、速度・圧力を固定した移流項の差です。"
            "保存面と差分後は保存流量からの理想補正が基準です。"
            "「面積分を含む」は同じ重みで二次要素を正確に積分した理想補正との差です。"
            "境界形状、反復履歴や後続の積和の丸めは含みません。"
        )
    notes.append(
        "面流量・面エネルギーの区間は保存した離散グラフに対する計算です。"
        "設計荷重や連続方程式の総誤差を保証しません。"
    )
    progress(0.9, "曲面内の表示点を探索")
    params, fields = regular(flow, c, p, heat)
    np.savez(folder / "fields.npz", **fields)
    if heat:
        if np.nanmin(fields["temperature"]) <= 0:
            raise RuntimeError(
                "表示用の温度が絶対零度以下です。熱負荷と格子を見直してください。"
            )
        floor = directed(min(heat.rise[0], heat.absolute[0]), False)
        ceiling = directed(max(heat.rise[1], heat.absolute[1]), True)
        add("min_P2", "二次要素内の最低温度の下限", "K", floor)
        add("max_P2", "二次要素内の最高温度の上限", "K", ceiling)
        notes.append(
            "温度の上下限は、温度上昇と設定温度の和、および書出し用の絶対温度を、各二次要素の内部と境界で評価したものです。"
        )
        np.savez_compressed(
            folder / "temperature.npz", rise=heat.theta, absolute=heat.T
        )
        Tmin = min(floor, float(np.nanmin(fields["temperature"])))
        Tmax = max(ceiling, float(np.nanmax(fields["temperature"])))
        lo = min(p["Tin"], p["Tw"]) if heat.mode in ("body", "wall") else p["Tin"]
        if (heat.mode == "developed" or p["generation"] >= 0) and (
            heat.mode != "flux" or p["heat_flux"] >= 0
        ):
            check(
                "下限温度を下回る量（二次要素全体・表示点）",
                max(0.0, lo - Tmin),
                0.01,
                "K",
            )
        if (
            heat.mode in ("body", "wall")
            and p["generation"] <= 0
            and p["viscous"] == "off"
        ):
            check(
                "上限温度を上回る量（二次要素全体・表示点）",
                max(0.0, Tmax - max(p["Tin"], p["Tw"])),
                0.01,
                "K",
            )
    if g.d == 2:
        end = fields["ux"][:, -1]
        yy = fields["y"]
    else:
        end = fields["ux"][len(fields["z"]) // 2, :, -1]
        yy = fields["y"]
    pairs = [(y, v) for y, v in zip(yy, end) if np.isfinite(v)]
    if len(pairs) > 1:
        curve(
            "出口断面の流速" if d == 2 else "出口中央断面の流速",
            "y (m)",
            "uₓ (m/s)",
            pairs,
        )
    progress(0.96, "元の要素と解析値を保存")
    volume_file(folder, flow, p, heat)
    notes.append(
        "定常、非圧縮、一定物性の層流を仮定。出口の弱境界条件は (μ∇u − pI)n = 0 です。"
        "三次元では奥行方向にも計算し、二次元の力と熱流は奥行1 mあたりです。"
    )
    notes.append(
        "格子を細かくし、抗力・圧力差・熱量の変化をご確認ください。"
        "表示場は二次速度・一次圧力を元の曲面要素内で補間しています。"
    )
    return {
        "dim": d,
        "mesh_attempts": c.mesh_attempts,
        "method": "KASUMI · 曲面 P2/P1・面流量射影・要素内発散補正"
        + ("・熱輸送" if heat else ""),
        "scope": "一定物性の非圧縮定常層流。固定壁。乱流・非定常剥離は対象外。",
        "metrics": metrics,
        "fields": params,
        "checks": checks,
        "notes": notes,
        "curves": curves,
        "temperature_range": (
            {k: list(map(str, getattr(heat, k))) for k in ("rise", "absolute")}
            if heat
            else None
        ),
        "certificate": signed,
        "recovered": recovered,
        "reference": DFG_URL if any(row[0] == "dfg_cd" for row in metrics) else "",
    }
