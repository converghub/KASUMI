"""Point samples for postprocessing. Integral guarantees do not use pixels."""

import math
from fractions import Fraction
from itertools import pairwise

import numpy as np

FIELDS = [
    ["pressure", "法線圧縮応力", ""],
    ["temperature", "温度", ""],
    ["density", "密度（1成分）", ""],
    ["energy", "比内部エネルギー", ""],
    ["vorticity", "渦度 y（波面以外）", ""],
    ["curl_x", "渦度 x（滑り面以外）", ""],
    ["ux", "軸方向速度", ""],
    ["uy", "速度 y", ""],
    ["uz", "速度 z（成分＋）", ""],
    ["uz_minus", "速度 z（成分−）", ""],
    ["speed", "速さ（成分＋）", ""],
    ["drag", "抵抗発熱密度（1成分）", ""],
    ["viscous", "液体粘性発熱密度（1成分）", ""],
    ["solid", "固体粘性発熱密度（1成分）", ""],
    ["flux", "熱流束 y（1成分）", ""],
    ["compression", "密度比 ρ₀/ρ", ""],
    ["strain", "固体のせん断変形 F₃₂", ""],
    ["material", "気体 1・液体 2・固体 3", ""],
]


def mid(v):
    return float(v.mid)


def positions(run, t):
    """x locations of material surfaces and fronts at the requested time."""
    g, l = run.gas, run.liquid
    D, T = run.depth.mid, run.arrival.mid
    # Round the location once. At a seam use the event time itself so
    # that an unphysical sliver cannot appear between coincident fronts.
    clock = next(
        (s.mid for s in (run.start, run.arrival, run.finish) if t == mid(s)),
        Fraction(t),
    )
    a = max(0, clock)
    b = max(0, clock - T)
    x = {
        "gas_face": float(g.speed.mid * a),
        "solid_face": float(D + l.speed.mid * b),
        "incident": float(g.source.s.mid * min(0, clock)),
        "gas_head": float(g.rear.mid * a),
        "gas_tail": float(g.tip.mid * a),
        "water": float(D if a >= T else l.source.s.mid * a),
        "liquid_head": float(D + l.rear.mid * b),
        "liquid_tail": float(D + l.tip.mid * b),
        "solid_front": float(D + run.c.mid * b),
    }
    if run.finish == run.back and t == mid(run.finish):
        x["liquid_head"] = x["gas_face"]
        if l.mode >= 0:
            x["liquid_tail"] = x["gas_face"]
    return x


def _boundaries(run, t, a):
    """Active cuts in physical order. A matched wave has no cut."""
    T = mid(run.arrival)
    yield "左端", mid(run.left)
    if t < 0:
        yield "入射波", a["incident"]
    if t > 0 and run.gas.mode:
        yield "気体反射波", a["gas_head"]
        if run.gas.mode < 0:
            yield "気体膨張扇の後端", a["gas_tail"]
    yield "気液面", a["gas_face"]
    if 0 < t < T:
        yield "液体透過波", a["water"]
    if t > T and run.liquid.mode:
        if not (t == mid(run.finish) and run.finish == run.back):
            yield "液体反射波", a["liquid_head"]
        if run.liquid.mode < 0:
            yield "液体膨張扇の後端", a["liquid_tail"]
    yield "液固面", a["solid_face"]
    if t > T:
        yield "固体波", a["solid_front"]
    yield "右端", mid(run.right)


def _vortex_points(p, run, t, a):
    """Invert the gas mass coordinate near the transported vortex.

    In a plateau Y = (ρ/ρ₀)(x-ut). In a fan -Y is proportional to
    c**((γ+1)/(γ-1)), with c affine in x. The zeroes and minima of the
    normalized vorticity occur at |s| = 1 and sqrt(3), respectively.
    """
    if not p or not p["curl"]:
        return (), False
    g = run.gas
    center = mid(g.source.s * run.start / 2)
    width = p["tolerance"] * mid(g.source.a.c) / abs(p["curl"])
    post = mid(g.post.rho) / p["gas_density"]
    out = mid(g.out.rho) / p["gas_density"]
    shift = mid(g.source.v) * t
    head = post * (a["gas_head"] - shift)
    tail = out * (a["gas_tail"] - a["gas_face"])

    def position(label):
        if t <= 0 and label >= a["incident"]:
            return label
        if t <= 0 or not g.mode or label <= head:
            return shift + label / post
        if g.mode > 0 or label >= tail:
            return a["gas_face"] + label / out
        slope = mid((g.post.g - 1) / (g.post.g + 1))
        jump = math.expm1(slope * math.log(label / head))
        return a["gas_head"] - t * mid(g.post.c) * jump / slope

    x0 = position(center)
    if not math.isfinite(width):
        return (x0,), False
    if position(center - width) == x0 or (
        center + width <= 0 and position(center + width) == x0
    ):
        # Do not manufacture a peak at a rounded coordinate.
        return (), True
    points = [x0]
    for r in (0.25, 0.5, 0.75, 1.0, 1.25, 1.5, math.sqrt(3), 2.0, 3.0, 5.0, 10.0):
        for label in (center - r * width, center + r * width):
            if label < 0:
                points.append(position(label))
    return points, False


def sampling_notes(run, times, p=None):
    """Report under-resolved features independently of the heat budget."""
    narrow, missing = set(), set()
    lost_vortex = False
    for _, t in times:
        a = positions(run, t)
        cuts = _boundaries(run, t, a)
        lost_vortex = lost_vortex or _vortex_points(p, run, t, a)[1]
        for (start, lo), (end, hi) in pairwise(cuts):
            if math.nextafter(lo, math.inf) >= hi:
                missing.add(f"{start}～{end}")
            elif math.nextafter(lo, math.inf, steps=8) >= hi:
                narrow.add(f"{start}～{end}")
    notes = []
    for regions, message in [
        (missing, "内部の標本を取れません"),
        (narrow - missing, "内部の標本を 8 点以上取れません"),
    ]:
        if regions:
            names = "、".join(sorted(regions))
            notes.append(
                f"一部の時刻で {names} の幅が小さく、倍精度座標では{message}。"
            )
    if lost_vortex:
        notes.append(
            "一部の時刻で渦の中心と渦度の零点を倍精度座標で区別できません。"
            "断面の標本では渦度の極値を捉えられない場合があります。"
        )
    return notes


def _axis(p, run, t, a, n):
    """Reserve points per open region and distribute the rest by length."""
    bounds = [v for _, v in _boundaries(run, t, a)]
    if any(lo > hi for lo, hi in pairwise(bounds)):
        raise ValueError("倍精度の表示座標で波面の順序を確認できません。")
    if a["gas_face"] >= a["solid_face"]:
        raise ValueError("倍精度の表示座標で気液面と液固面を区別できません。")
    if a["solid_face"] >= bounds[-1]:
        raise ValueError("倍精度の表示座標で液固面と固体の右端を区別できません。")
    # At each cut keep the left trace and the closest representable
    # right trace. Their midpoint preserves the physical width, even
    # when the sampling densities on the two sides differ greatly.
    points = set(bounds)
    points.update(math.nextafter(v, bounds[-1]) for v in bounds[1:-1])
    focus, _ = _vortex_points(p, run, t, a)
    points.update(v for v in focus if bounds[0] < v < a["gas_face"])
    count = len(bounds) - 1
    per = n // (2 * count)
    extra = n - len(points) - per * count
    span = bounds[-1] - bounds[0]
    for lo, hi in pairwise(bounds):
        k = per + int(extra * ((hi - lo) / span))
        points.update(np.linspace(lo, hi, k + 2)[1:-1])
    # Recover fractional quotas and any coincident rounded points in
    # nearly matched waves by bisecting the largest remaining gaps.
    x = sorted(points)
    while len(x) < n:
        j = int(np.argmax(np.diff(x)))
        x.insert(j + 1, (x[j] + x[j + 1]) / 2)
    if len(x) != n or any(lo >= hi for lo, hi in pairwise(x)):
        raise ValueError("表示座標を倍精度で分割できません。")
    return np.asarray(x)


def _temperature(f):
    try:
        temp = mid(f.temp)
    except OverflowError:
        temp = math.inf
    if not 0 < temp < math.inf:
        raise ValueError(
            "温度を倍精度の正の有限値で表示できません。初期圧力・比熱・温度を確認してください。"
        )
    return temp


def samples(p, run, t, full):
    """Sample the plus constituent, both physical y sheets and both z faces.

    All fields are z independent. At a jump the sample uses the left
    trace. At time seams we use the earlier row. Sampling axes are for
    visualization, independent of the two band widths used for error.
    """
    with np.errstate(over="raise", invalid="raise", divide="raise"):
        try:
            return _samples(p, run, t, full)
        except (OverflowError, FloatingPointError) as exc:
            raise ValueError("表示場の値が倍精度の計算範囲を超えました。") from exc


def _samples(p, run, t, full):
    g, l = run.gas, run.liquid
    T = mid(run.arrival)
    n, m = (576, 64) if full else (288, 32)
    a = positions(run, t)
    x = _axis(p, run, t, a, n)
    # Keep the two slip sheets exactly symmetric at both resolutions.
    ya = np.arange(1 - m, m, 2, dtype=float) / (m - 1)
    y = ya[:, None]
    sign = np.sign(y)
    gas = x <= a["gas_face"]
    liquid = (x > a["gas_face"]) & (x <= a["solid_face"])
    solid = x > a["solid_face"]
    material = gas * 1.0 + liquid * 2.0 + solid * 3.0
    rho, pressure, u, temp, energy, reference = np.zeros((6, n))
    expanding = np.zeros(n, dtype=bool)

    def plateau(mask, f, speed):
        if not mask.any():
            return
        rho[mask] = mid(f.rho)
        pressure[mask] = mid(f.p)
        u[mask] = speed
        temp[mask] = _temperature(f)
        energy[mask] = mid(f.energy / f.rho)

    def echo(mask, wave, head, tail):
        source = wave.source
        if wave.mode == 0:
            plateau(mask, wave.post, mid(source.v))
            return
        plateau(mask & (x <= head), wave.post, mid(source.v))
        plateau(mask & (x > tail), wave.out, mid(wave.speed))
        if wave.mode > 0:
            return
        fan = mask & (x > head) & (x <= tail)
        if not fan.any():
            return
        expanding[fan] = True
        # Sound speed and u are affine inside the fan. Use the low
        # pressure endpoint to avoid subtracting two nearly equal large
        # pressures or dividing by a rounded subnormal heat capacity.
        f = wave.out
        w = (tail - x[fan]) / (tail - head)
        log_c = np.log1p(w * mid((wave.post.c - f.c) / f.c))
        log_rho = 2 * log_c / mid(f.g - 1)
        rho[fan] = mid(f.rho) * np.exp(log_rho)
        u[fan] = w * mid(source.v) + (1 - w) * mid(wave.speed)
        # Form the specific coefficients before rounding. A subnormal
        # pressure offset must not erase a representable P/ρ.
        with np.errstate(under="ignore"):
            pressure[fan] = mid(f.p) + mid(f.P) * np.expm1(mid(f.g) * log_rho)
            temp[fan] = _temperature(f) * np.exp(2 * log_c)
            energy[fan] = (
                mid(f.energy / f.rho)
                + mid(f.P / ((f.g - 1) * f.rho)) * np.expm1(2 * log_c)
                + mid(f.pinf / f.rho) * np.expm1(-log_rho)
            )

    if t <= 0:
        plateau(gas & (x <= a["incident"]), g.post, mid(g.source.v))
        plateau(gas & (x > a["incident"]), g.source.a, 0.0)
        plateau(liquid, l.source.a, 0.0)
    else:
        echo(gas, g, a["gas_head"], a["gas_tail"])
        if t <= T:
            plateau(liquid & (x <= a["water"]), l.post, mid(l.source.v))
            plateau(liquid & (x > a["water"]), l.source.a, 0.0)
        else:
            echo(liquid, l, a["liquid_head"], a["liquid_tail"])
    age = t - mid(run.start)
    loaded = solid & (x <= a["solid_front"])
    rho[solid] = mid(run.rho)
    rho[loaded] = mid(run.rho / run.J)
    u[loaded] = mid(l.speed)
    pressure[solid] = p["pressure"]
    pressure[loaded] = mid(l.out.p)
    temp[solid] = 1 + p["damping"] * p["rate"] ** 2 * age
    energy[solid] = temp[solid]
    energy[loaded] += p["pressure"] * mid((1 - run.J) / run.rho)
    reference[gas] = p["gas_density"]
    reference[liquid] = mid(l.source.a.rho)
    reference[solid] = mid(run.rho)

    if np.any(rho <= 0):
        raise ValueError("表示場の密度を倍精度の正の値で表せません。")
    if np.any((u > 0) & (pressure <= 0)):
        raise ValueError("衝撃後の圧力を倍精度の正の値で表せません。")
    try:
        # A positive subnormal remains a valid sample. Zero is not.
        with np.errstate(under="ignore"):
            theta = temp * (1 + liquid * (2 - np.abs(y) - y**2 / 2))
    except FloatingPointError as exc:
        raise ValueError("温度が倍精度の表示範囲を超えました。") from exc
    if np.any(theta <= 0):
        raise ValueError("温度を倍精度の正の値で表せません。")
    drift = p["drift"] * math.exp(-age)
    alpha, V = p["shear"], p["slip"]
    # The mass coordinate below also covers the interior of the fan
    # because x/t = u−c there. Its axial derivative equals ρ/ρ_initial.
    c = mid(g.source.a.c)
    center = mid(g.source.s * run.start / 2)
    delta = p["tolerance"] * c
    ratio = rho[gas] / p["gas_density"]
    label = ratio * (x[gas] - u[gas] * t)
    label[x[gas] == a["gas_face"]] = 0.0
    # s = Ω(label-center)/δ. Normalize (1,s) without forming s²
    # or (1+s²)², both of which can overflow for finite inputs.
    curl = np.zeros(n)
    lateral = (alpha * y + sign * V) * liquid + p["rate"] * y * solid
    # The far tails can be subnormal. Apply the density factor before
    # the second c0 so that a representable tail is not lost in c0².
    with np.errstate(under="ignore"):
        z = p["curl"] * (label - center)
        norm = np.hypot(delta, z)
        c0, c1 = delta / norm, z / norm
        curl[gas] = p["curl"] * ratio * c0 * c0 * (c0 - c1) * (c0 + c1)
        lateral[:, gas] = p["mach"] * c - delta * c0 * c1
    plus = lateral + drift * liquid
    wet = liquid & ~expanding
    viscous = rho * wet * p["nu"] * alpha**2
    # Weight by density before the final multiply: drift² alone can
    # underflow while its contribution to the measured field still fits.
    # In the fan drag and its flux can decay into the subnormal range.
    with np.errstate(under="ignore"):
        drag = rho * liquid * drift * drift
        heat_flux = (drag + viscous) * y + sign * wet * rho * p["nu"] * alpha * V
    columns = {
        "pressure": pressure,
        "temperature": theta,
        "density": rho,
        "energy": energy,
        "vorticity": curl,
        "curl_x": liquid * alpha + solid * p["rate"],
        "ux": u,
        "uy": np.zeros(n),
        "uz": plus,
        "uz_minus": lateral - drift * liquid,
        "speed": np.hypot(u, plus),
        "drag": drag,
        "viscous": viscous,
        "solid": solid * rho * p["damping"] * p["rate"] ** 2,
        "flux": heat_flux,
        "compression": reference / rho,
        "strain": solid * p["rate"] * age,
        "material": material,
    }
    fields = {"x": x, "y": ya, "z": np.array([0.0, 1.0])}
    for key, name, _ in FIELDS:
        arr = columns[key]
        if not np.isfinite(arr).all():
            raise ValueError(f"{name}を倍精度の有限値で表示できません。")
        fields[key] = np.broadcast_to(arr, (2, m, n))
    return fields


def frames(run):
    """Sample both collisions exactly and the interiors of all three stages."""
    a, T, b = mid(run.start), mid(run.arrival), mid(run.finish)
    times = [
        *np.linspace(a, 0.0, 9),
        *np.linspace(0.0, T, 9)[1:],
        *np.linspace(T, b, 9)[1:],
    ]
    if any(first >= last for first, last in pairwise(times)):
        raise ValueError(
            "観測時刻を倍精度で区別できません。観測範囲を確認してください。"
        )
    return [[f"frame-{i:03d}.npz", float(t)] for i, t in enumerate(times)]


def vtk(stream, fields):
    """Legacy binary rectilinear output, shared by writer and replay."""

    def line(s):
        stream.write((s + "\n").encode("ascii"))

    def numbers(x):
        stream.write(np.asarray(x, dtype=">f8").tobytes(order="C"))
        stream.write(b"\n")

    line("# vtk DataFile Version 3.0")
    line("KASUMI impact - nondimensional - plus stream with paired axial data")
    line("BINARY")
    line("DATASET RECTILINEAR_GRID")
    line("DIMENSIONS " + " ".join(str(fields[k].size) for k in "xyz"))
    for k in "xyz":
        line(f"{k.upper()}_COORDINATES {fields[k].size} double")
        numbers(fields[k])
    line(f"POINT_DATA {fields['pressure'].size}")
    for key, *_ in FIELDS:
        line(f"SCALARS {key} double 1")
        line("LOOKUP_TABLE default")
        numbers(fields[key])
    line("VECTORS velocity_plus double")
    numbers(np.stack([fields["u" + k] for k in "xyz"], axis=-1))
