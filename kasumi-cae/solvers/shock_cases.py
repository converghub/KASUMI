"""Initial data, measured quantities and after-the-fact verification."""

import math

import numpy as np

from .shock_core import Transport, advance
from .shock_reference import oblique_shock, shock_tube, tube_averages
from .shock_report import generated


def crossing(x, value, level):
    """Rightmost downward crossing, interpolated between adjacent samples."""
    idx = np.flatnonzero((value[:-1] >= level) & (value[1:] < level))
    if not len(idx):
        raise ValueError(
            "圧力波面を分離できません。分割数を増やすか、波面を領域内に収めてください。"
        )
    j = idx[-1]
    return x[j] + (x[j + 1] - x[j]) * (value[j] - level) / (value[j] - value[j + 1])


def plateau(x, w, begin, front, base, wedge):
    """Measure a postshock state and a pressure-area equivalent front.

    No benchmark values enter this operation. The interval discards one
    quarter at each end to reduce wall, shock and contact contamination.
    """
    inner = (x > begin + 0.25 * (front - begin)) & (x < begin + 0.75 * (front - begin))
    if inner.sum() < 3:
        raise ValueError(
            "衝撃波下流の測定幅が不足しています。分割数を増やすか終了時刻を延ばしてください。"
        )
    mean = w[:, inner].mean(axis=1)
    start = 0 if wedge else round(len(x) * 0.5 * (begin + front))
    if mean[3] <= base:
        raise ValueError(
            "下流圧力を分離できません。圧力差を大きくするか分割数を増やしてください。"
        )
    width = (w[3, start:] - base).sum() / (mean[3] - base)
    area_front = (start + width) / len(x)
    return mean, area_front, int(inner.sum())


def benchmark_heat(out, measured, predicted, plateau_value=None):
    """Keep the uncorrected diagnostic and postprocessed estimate separate."""
    out.metric("heat_ref", "単一衝撃波の理論超過", out.unit, predicted)
    out.metric("heat_error", "正味超過と理論値の差", out.unit, measured - predicted)
    if abs(predicted / out.scale) > 1.0e-12:
        out.check(
            "正味超過の理論値との差", 100 * abs(measured / predicted - 1), 10.0, "%"
        )
        if plateau_value is not None:
            out.metric(
                "heat_fit", "圧力面積と下流平均による超過推定", out.unit, plateau_value
            )
            out.check(
                "下流平均による超過推定の差",
                100 * abs(plateau_value / predicted - 1),
                5.0,
                "%",
            )
            out.notes.append(
                "下流平均による推定は単一の圧縮波と一様な下流を仮定します。"
                "計算場の値は推定値で置き換えていません。"
            )
    else:
        out.check(
            "無加熱・微弱圧縮時の無次元超過差",
            abs((measured - predicted) / out.scale),
            1.0e-9,
        )


def wedge(out):
    p, n, g = out.p, out.n, out.g
    theta = math.radians(p["angle"])
    m = p["mach"]
    jump = oblique_shock(m, theta, g)
    us = m * math.sqrt(g) * math.cos(theta)
    if us <= 1.02 * math.sqrt(g) or jump.mach < 1.02 or (theta and jump.slope >= 0.90):
        raise ValueError(
            "この条件では下流の超音速性または外縁までの余白が不足します。"
            "くさび半角を小さくするか入口マッハ数を上げてください。"
        )
    init = np.array([1.0, us, -m * math.sqrt(g) * math.sin(theta), 1.0, 1.0])
    dx = 1 / n
    y = (np.arange(n) + 0.5) * dx
    x = np.linspace(0.0, 1.0, n + 1)
    model = Transport(g, dx, "wedge", init, out.high)
    w = np.broadcast_to(init[:, None], (5, n)).copy()
    start, q = model.integrals(w), model.conserved(w)
    field = np.empty((5, n, n + 1))
    field[:, :, 0] = w
    wall = np.empty(n)
    pos = 0.0
    for i, target in enumerate(x[1:], 1):
        prev = model.book.wall
        while pos < target:
            dt = min(target - pos, model.step_limit(w))
            w, q, used = model.step(w, q, dt)
            pos += used
            if model.steps > 32 * n:
                raise RuntimeError(
                    "音速に近く空間進行が停滞しました。くさび半角を小さくしてください。"
                )
        wall[i - 1] = (model.book.wall - prev) / dx
        field[:, :, i] = w
        out.update(pos, "壁面に沿って圧力と保存流束を計算中")
    sw = (x[1:] + x[:-1]) / 2
    load = (model.book.wall - 1) * out.pressure * out.l
    out.scope = "二次元の付着斜め衝撃波。すべり壁に沿う超音速領域で弱い枝を検証します。"
    out.notes.append(
        "x は頂点から壁に沿う距離、y は壁面からの法線距離です。"
        "荷重は入口静圧を差し引いた片面・単位奥行きあたりの値です。"
    )
    out.metric("p2", "壁面平均静圧", "Pa", model.book.wall * out.pressure)
    out.metric("load", "壁面法線荷重", "N/m", load)
    out.metric("drag", "主流方向の圧力抵抗", "N/m", load * math.sin(theta))
    out.metric(
        "moment",
        "頂点まわりの荷重モーメント（時計回り正）",
        "N·m/m",
        np.mean(sw * (wall - 1)) * out.pressure * out.l**2,
    )
    out.metric("wall_ratio", "壁面平均圧力比", "", model.book.wall)
    out.metric("wall_ref", "理論圧力比", "", jump.pressure)
    out.check(
        "壁面平均静圧の理論値との差",
        100 * abs(model.book.wall / jump.pressure - 1),
        1.0,
        "%",
    )
    out.check("外縁の静圧変化", 100 * abs(field[3, -1] - 1).max(), 0.1, "%")
    out.check(
        "壁面方向の最小マッハ数",
        (field[1] * np.sqrt(field[0] / (g * field[3]))).min(),
        1.0,
        "",
        ">=",
    )
    if theta:
        front = crossing(y, w[3], 0.5 * (1 + w[3, 0]))
        (r, u, v, pressure, z), height, count = plateau(y, w, 0.0, front, 1.0, True)
        fitted = height * u * (pressure - z**g) / (g - 1)
        mask = x >= 0.4
        line = np.array(
            [crossing(y, a, 0.5 * (1 + pressure)) for a in field[3, :, mask]]
        )
        slope, _ = np.polyfit(x[mask], line, 1)
        beta = theta + math.atan(slope)
        out.metric("beta", "圧力半値線からの衝撃波角", "°", math.degrees(beta))
        out.metric("beta_ref", "理論衝撃波角", "°", math.degrees(jump.beta))
        out.metric(
            "m2", "下流マッハ数", "", math.hypot(u, v) * math.sqrt(r / (g * pressure))
        )
        out.metric("T2", "下流静温", "K", pressure / r * out.temp)
        out.metric("rho2", "下流密度", "kg/m³", r * out.rho)
        out.metric("samples", "出口の下流平均セル数", "", count)
        out.check(
            "衝撃波角の理論値との差", abs(math.degrees(beta - jump.beta)), 0.2, "°"
        )
        out.curve(
            "圧力半値線",
            "壁に沿う距離 (m)",
            "衝撃波の高さ (m)",
            x[mask] * out.l,
            line * out.l,
        )
    else:
        fitted = 0.0
        out.notes.append("くさび半角がゼロなので一様流です。衝撃波角を算出しません。")
    coverage = np.clip(x[None, 1:] * jump.slope * n - np.arange(n)[:, None], 0.0, 1.0)
    pref = 1.0 + (jump.pressure - 1) * coverage
    err = abs(field[3, :, 1:] - pref).sum() / pref.sum()
    out.check("静圧分布の相対 L1 差", err * 100, 2.0, "%")
    b = out.balances(model, start, w)
    benchmark_heat(out, b["net_excess"], jump.heat * out.scale, fitted * out.scale)
    out.states(field, x, y)
    out.curve(
        "壁面圧力", "壁に沿う距離 (m)", "静圧 (Pa)", sw * out.l, wall * out.pressure
    )
    out.curve(
        "出口断面", "壁からの距離 (m)", "静圧 (Pa)", y * out.l, w[3] * out.pressure
    )
    out.csv(
        "wall.csv",
        ["s_m", "wall_Pa", "gauge_Pa"],
        sw * out.l,
        wall * out.pressure,
        (wall - 1) * out.pressure,
    )


def tube(out):
    p, n, g = out.p, out.n, out.g
    pr, rr = p["ratio_p"], p["ratio_rho"]
    ref = shock_tube(pr, rr, g)
    travel = max(math.sqrt(g), ref.speed)
    end = p["end_time"] / out.time or min(0.2, 0.45 / travel)
    if end * travel > 0.475:
        raise ValueError(
            f"波が管端に近づきます。終了時刻は {0.475 * out.time / travel:.5g} 秒以下、"
            "または自動の 0 にしてください。"
        )
    probe = p["probe"] / out.l or 0.75
    if not 0.5 < probe < 1.0:
        raise ValueError(
            "圧力計は管中央より右で管端より内側に置くか、0 で自動にしてください。"
        )
    gap = p["probe_gap"] / out.l or min(0.05, 0.5 * (probe - 0.5), 0.5 * (1 - probe))
    gauges = np.array([probe - gap, probe, probe + gap])
    if gauges[0] <= 0.5 or gauges[-1] >= 1.0:
        raise ValueError(
            "3 個の圧力計が管の右半分に収まるよう、圧力計の間隔を小さくしてください。"
        )
    dx = 1 / n
    if gauges[0] < 0.5 + dx or gauges[-1] > 1 - 0.5 * dx:
        raise ValueError(
            "圧力計の補間に必要な格子が不足しています。隔膜や管端から離すか分割数を増やしてください。"
        )
    x = (np.arange(n) + 0.5) * dx
    left_fraction = np.clip(0.5 * n - np.arange(n), 0.0, 1.0)
    left = np.array([1.0, 0.0, 0.0, 1.0, 1.0])
    right = np.array([rr, 0.0, 0.0, pr, pr ** (1 / g)])
    w = left[:, None] * left_fraction + right[:, None] * (1.0 - left_fraction)
    model = Transport(g, dx, "tube", left, out.high, trace_blend=True)
    start, q = model.integrals(w), model.conserved(w)
    time, traces = [0.0], [np.interp(gauges, x, w[3])]
    out.watch(0.0, w)
    while time[-1] < end:
        dt = min(end - time[-1], model.step_limit(w))
        w, q, used = model.step(w, q, dt)
        time.append(time[-1] + used)
        traces.append(np.interp(gauges, x, w[3]))
        out.watch(time[-1], w)
        out.update(time[-1] / end, "波の伝播と圧力計の履歴を計算中")
    time = np.asarray(time)
    traces = np.asarray(traces).T
    sample = traces[1]
    out.scope = "一次元の隔膜開放。左右とも初速ゼロ、左が高圧側で、管端に波が届く前までを扱います。"
    out.notes.append(
        "隔膜位置は管長の半分です。圧力計は隣接セルの線形補間で、表示帯の厚さは物理寸法ではありません。"
    )
    if pr < 1.0:
        fast = (x > 0.5) & (w[1] >= 0.9 * w[1].max())
        if not fast.any():
            raise ValueError(
                "波が十分発達していません。終了時刻か分割数を増やしてください。"
            )
        level = 0.5 * (pr + np.median(w[3, fast]))
        mid = crossing(x, w[3], level)
        begin = 0.5 + w[1].max() * end
        (r, u, _, pressure, z), front, count = plateau(x, w, begin, mid, pr, False)
        contact = 0.5 + u * end
        fitted = (front - contact) * (pressure - z**g) / (g - 1)
        out.metric("p2", "衝撃波直後の平均静圧", "Pa", pressure * out.pressure)
        out.metric("p2_ref", "理論下流圧力", "Pa", ref.pressure * out.pressure)
        out.metric("front", "圧力面積による波面位置", "m", front * out.l)
        out.metric(
            "shock_speed", "波面の平均速度", "m/s", (front - 0.5) * out.speed / end
        )
        out.metric("u2", "下流速度", "m/s", u * out.speed)
        out.metric("T2", "下流静温", "K", pressure / r * out.temp)
        out.metric("samples", "下流平均セル数", "", count)
        out.check(
            "下流圧力の理論値との差", abs(pressure / ref.pressure - 1) * 100, 2.0, "%"
        )
        out.check(
            "波面位置の理論値との差",
            abs(front - (0.5 + ref.speed * end)) / dx,
            2.0,
            "セル",
        )
        threshold = 0.5 * (pr + pressure)
        arrivals = []
        for trace in traces:
            hits = np.flatnonzero((trace[1:] >= threshold) & (trace[:-1] < threshold))
            if len(hits):
                j = hits[0]
                delta = (threshold - trace[j]) / (trace[j + 1] - trace[j])
                arrivals.append(time[j] + (time[j + 1] - time[j]) * delta)
            else:
                arrivals.append(None)
        arrival = arrivals[1]
        if arrival is not None:
            out.metric("arrival", "圧力半値の初回到達時刻", "s", arrival * out.time)
            out.check(
                "到達時刻差の波面移動距離",
                abs(arrival * ref.speed - (probe - 0.5)) / dx,
                2.0,
                "セル",
            )
        else:
            out.notes.append("終了時刻までに中央の圧力計で半値通過を検出していません。")
        if None not in arrivals and arrivals[0] < arrivals[1] < arrivals[2]:
            # Average the three pairwise time-of-flight speeds. Neither
            # the theoretical wave speed nor sensor amplitude is fitted.
            dt01, dt12 = np.diff(arrivals)
            tof = gap * (1 / dt01 + 1 / dt12 + 2 / (dt01 + dt12)) / 3
            out.metric(
                "mach_tof",
                "3 点の通過時刻からの衝撃波マッハ数",
                "",
                tof / math.sqrt(g * pr / rr),
            )
            out.metric("u_tof", "3 点の通過時刻からの波速", "m/s", tof * out.speed)
            out.check("圧力計間の格子間隔数", gap / dx, 4.0, "セル", ">=")
            out.check(
                "通過時刻による波速の理論値との差",
                abs(tof / ref.speed - 1) * 100,
                2.0,
                "%",
            )
        else:
            out.notes.append(
                "3 点すべての半値通過を順に検出できず、通過時刻による波速は未算出です。"
            )
    else:
        out.metric("p2", "右端静圧", "Pa", w[3, -1] * out.pressure)
        out.notes.append(
            "左右等圧の静止接触面です。圧力波や衝撃波の到達時刻を算出しません。"
        )
        fitted = 0.0
    out.metric("probe", "中央圧力計の位置", "m", probe * out.l)
    out.metric("probe_gap", "圧力計の間隔", "m", gap * out.l)
    out.metric("p_peak", "圧力計の最高静圧", "Pa", sample.max() * out.pressure)
    out.metric("end", "終了時刻", "s", end * out.time)
    rho, pressure, proj = tube_averages(n, end, pr, rr, g, ref)
    out.check(
        "静圧分布の相対 L1 差",
        abs(w[3] - pressure).sum() / pressure.sum() * 100,
        2.0,
        "%",
    )
    out.check("密度分布の相対 L1 差", abs(w[0] - rho).sum() / rho.sum() * 100, 3.0, "%")
    b = out.balances(model, start, w)
    exact = ref.rate * end * out.scale
    benchmark_heat(out, b["net_excess"], exact, fitted * out.scale)
    projected = (proj - start[6]) * out.scale
    out.metric(
        "projection", "厳密解をセル平均した際の超過差", out.unit, projected - exact
    )
    out.metric(
        "discrete",
        "セル平均した厳密解に対する超過差",
        out.unit,
        b["net_excess"] - projected,
    )
    out.states(w, x, np.array([-0.02, 0.02]))
    out.curve(
        "圧力計の時刻歴",
        "時刻 (s)",
        "静圧 (Pa)",
        time * out.time,
        sample * out.pressure,
    )
    out.curve("管内圧力", "軸方向位置 (m)", "静圧 (Pa)", x * out.l, w[3] * out.pressure)
    out.csv(
        "probe.csv",
        ["time_s", "left_Pa", "center_Pa", "right_Pa"],
        time * out.time,
        *(traces * out.pressure),
    )


def compact_vortex(x, y, center, u, sigma, g):
    """Radially balanced isentropic compact vortex in a translating gas."""
    X, Y = np.meshgrid((x - center) / 0.13, y / 0.13)
    k = np.maximum(0.0, 1 - X * X - Y * Y)
    c = math.sqrt(7.0) * (7 / 6) ** 3 * sigma
    tau = 1 - (g - 1) * c * c * k**7 / 14
    rho = tau ** (1 / (g - 1))
    spin = math.sqrt(g) * c * k**3
    return np.array((rho, u - Y * spin, X * spin, rho * tau, rho))


def interaction(values):
    return (values[0] - values[1]) - (values[2] - values[3])


def vortex(out):
    """Four matched controls. Reduce y exactly in uniform control problems."""
    p, n, g = out.p, out.n, out.g
    m, sigma = p["mach"], p["sigma"]
    u = math.sqrt(g) * m
    r2 = (g + 1) * m * m / ((g - 1) * m * m + 2)
    p2 = 1 + 2 * g / (g + 1) * (m * m - 1)
    u2 = u / r2
    end_limit = min(0.40 / u, 0.46 / (u2 + math.sqrt(g * p2 / r2)))
    end = p["end_time"] / out.time or min(0.33 / u, end_limit)
    if end > end_limit * (1 + 1.0e-12):
        raise ValueError(
            f"出口の影響を抑えるため、終了時刻は {end_limit * out.time:.5g} 秒以下"
            "または自動の 0 にしてください。"
        )
    ny = n // 2
    dx, dy = 1.0 / n, 0.5 / ny
    x = (np.arange(n) + 0.5) * dx
    y = (np.arange(ny) + 0.5) * dy - 0.25
    upstream = np.array([1.0, u, 0.0, 1.0, 1.0])
    # The downstream tracer records the earlier crossing of this shock.
    downstream = np.array([r2, u2, 0.0, p2, r2])
    base = compact_vortex(x, y, 0.32, u, sigma, g)
    plane = np.broadcast_to(upstream[:, None], (5, n)).copy()
    group, starts = [], []
    for shock, swirl in ((True, True), (True, False), (False, True), (False, False)):
        model = Transport(
            g,
            dx,
            "vortex" if swirl else "plane",
            upstream,
            out.high,
            dy,
            trace_blend=shock and swirl,
        )
        w = base.copy() if swirl else plane.copy()
        q = model.conserved(w)
        if shock:
            frac = np.clip(np.arange(n) + 1.0 - 0.5 * n, 0.0, 1.0)
            side = model.conserved(downstream).reshape((5,) + (1,) * (w.ndim - 1))
            q = (1 - frac) * q + frac * side
            w = model.primitive(q)
        starts.append(model.integrals(w))
        group.append((model, w, q))
    time = [0.0]
    out.watch(0.0, group[0][1])
    cumulative = [np.zeros(4)]
    while time[-1] < end:
        step = min(model.step_limit(w) for model, w, _ in group)
        group, used = advance(group, min(step, end - time[-1]))
        time.append(time[-1] + used)
        out.watch(time[-1], group[0][1])
        cumulative.append(
            np.array(
                [
                    generated(model, start, w)
                    for (model, w, _), start in zip(group, starts)
                ]
            )
        )
        out.update(time[-1] / end, "衝撃波と渦の有無を同じ時間刻みで比較中")
    model, w, _ = group[0]
    names = ("shock_only", "vortex_only", "uniform")
    for name, (aux, state, _), start in zip(names, group[1:], starts[1:]):
        out.record(name, aux, start, state)
    _, shock_only, free, uniform = [item[1] for item in group]
    time = np.asarray(time) * out.time
    cumulative = np.asarray(cumulative).T * out.scale
    net = interaction(cumulative)
    delta_p = (w[3] - shock_only[3]) - (free[3] - uniform[3])
    out.scope = "二次元の垂直衝撃波と等エントロピー渦。上下周期、流入固定、出口は一定外挿の短時間比較です。"
    out.notes.extend(
        [
            (
                "圧力と正味超過の二重差は「両方あり − 衝撃波のみ − 渦のみ ＋ 一様流」です。"
                "初めから衝撃波の下流にある気体には、上流から受けた圧縮履歴を与えています。"
            ),
            "波と渦が干渉した場に厳密解を仮定していません。二重差には干渉で変わる数値誤差も残ります。",
        ]
    )
    out.metric(
        "p2",
        "中央下流域の平均静圧",
        "Pa",
        w[3, :, (x > 0.55) & (x < 0.75)].mean() * out.pressure,
    )
    out.metric("pmax", "最大静圧", "Pa", w[3].max() * out.pressure)
    out.metric("dp", "圧力二重差の最大絶対値", "Pa", abs(delta_p).max() * out.pressure)
    out.metric(
        "mean_dp", "圧力二重差の平均絶対値", "Pa", abs(delta_p).mean() * out.pressure
    )
    out.metric("interaction", "正味超過の二重差", out.unit, net[-1])
    out.metric("shock_only", "衝撃波のみの正味超過", out.unit, cumulative[1, -1])
    out.metric("vortex_only", "渦のみの正味超過", out.unit, cumulative[2, -1])
    out.metric("end", "終了時刻", "s", time[-1])
    out.notes.append(
        "波面近傍ではごく小さな位置差でも圧力差が大きくなります。"
        "平均絶対値を併記し、超過の二重差は格子を変えて符号も確認してください。"
    )
    if u * end < 0.05:
        out.notes.append("渦が初期衝撃面に届く前の時刻です。")
    analytic = compact_vortex(x, y, 0.32 + u * end, u, sigma, g)
    flat = 1.0 + (p2 - 1) * frac
    ref = 0.5 * u2 * end * (p2 - r2**g) / (g - 1) * out.scale
    out.metric("shock_ref", "衝撃波のみの理論超過", out.unit, ref)
    out.check(
        "衝撃波のみの正味超過の理論値との差",
        100 * abs(cumulative[1, -1] / ref - 1),
        10.0,
        "%",
    )
    out.check(
        "衝撃波のみの静圧分布の相対 L1 差",
        100 * abs(shock_only[3] - flat).sum() / flat.sum(),
        2.0,
        "%",
    )
    out.check(
        "渦のみの静圧分布の相対 L1 差",
        100 * abs(free[3] - analytic[3]).sum() / analytic[3].sum(),
        0.3,
        "%",
    )
    out.check(
        "出口静圧の初期値からの変化", 100 * abs(w[3, :, -1] / p2 - 1).max(), 0.1, "%"
    )
    out.balances(model, starts[0], w)
    out.states(w, x, y)
    out.field("interaction", "圧力の二重差", "Pa", delta_p * out.pressure)
    out.curve("超過の二重差", "時刻 (s)", "正味超過の二重差 (J/m)", time, net)
    out.curve("衝撃波と渦の干渉", "時刻 (s)", "正味超過 (J/m)", time, cumulative[0])
    out.curve(
        "中心線付近の静圧",
        "位置 x (m)",
        "静圧 (Pa)",
        x * out.l,
        w[3, ny // 2] * out.pressure,
    )
    out.csv(
        "interaction.csv",
        [
            "time_s",
            "both_J_m",
            "shock_J_m",
            "vortex_J_m",
            "uniform_J_m",
            "contrast_J_m",
        ],
        time,
        *cumulative,
        net,
    )
