"""Two sequential Riemann problems with outward rational enclosures.

Equations and notation follow research/proofs/formal/Impact*.lean. The
analytic argument supplies uniqueness, branch selection and the inverse
residual estimate. This independent Python evaluator is outside Lean's
trusted kernel. Every comparison deciding a branch is strict or exact.
"""

from dataclasses import dataclass, replace
from fractions import Fraction as Q
from math import isqrt

from .impact_interval import I, precision

ZERO = I(0)
ONE = I(1)


class Resolution(ArithmeticError):
    """Sign, orientation or event ordering not resolved at this precision."""


def value(v):
    """Interpret the saved, normalized decimal input exactly."""
    return v if isinstance(v, I) else I(Q(str(v)))


def smaller(a, b):
    return I(min(a.lo, b.lo), min(a.hi, b.hi))


def sign(v):
    if v.hi < 0:
        return -1
    if v.lo > 0:
        return 1
    if v == ZERO:
        return 0
    raise Resolution("接触面の反射の向きを確定できません。")


def positive(v, name):
    if v.lo <= 0:
        raise Resolution(f"{name}の正値性を確認できません。")
    return v


def real_power(x, y):
    # Avoid huge point denominators even for integer-valued EOS exponents.
    if y.lo == y.hi and y.lo.denominator == 1 and y.lo <= 8:
        try:
            return x**y
        except OverflowError:
            pass
    return (x.log() * y).exp()


@dataclass(frozen=True, slots=True)
class Load:
    """Z(x)^2 = C + B x on a fluid or longitudinal solid Hugoniot."""

    C: I
    B: I

    def squared(self, x):
        return self.C + self.B * x

    def z(self, x):
        return self.squared(x).sqrt()

    def v(self, x):
        return x / self.z(x)

    def upper(self, u):
        return self.B * u**2 + self.C.sqrt() * u


@dataclass(frozen=True, slots=True)
class Fluid:
    rho: I
    p: I
    g: I
    pinf: I
    cv: I
    q: I

    @property
    def P(self):
        return self.p + self.pinf

    @property
    def A(self):
        return self.g * self.P

    @property
    def B(self):
        return (self.g + 1) / 2

    @property
    def c(self):
        return (self.A / self.rho).sqrt()

    @property
    def load(self):
        return Load(self.rho * self.A, self.rho * self.B)

    @property
    def energy(self):
        """Caloric internal energy per current volume."""
        return self.P / (self.g - 1) + self.pinf + self.rho * self.q

    @property
    def temp(self):
        return self.P / ((self.g - 1) * self.rho * self.cv)

    def K(self, d):
        return self.A + self.B * d

    def r(self, d):
        # K(d)-d without cancellation.
        return self.K(d) / (self.A + (self.g - 1) * d / 2)

    def post(self, d):
        return replace(self, rho=self.rho * self.r(d), p=self.p + d)

    def speed(self, d):
        return self.load.z(d) / self.rho

    def inp(self, d):
        return (self.p + d / 2) * self.load.v(d)

    def heat(self, d):
        if d == ZERO:
            return ZERO
        r = self.r(d)
        excess = self.P + d - self.P * real_power(r, self.g)
        return positive(self.speed(d) * excess / (r * (self.g - 1)), "衝撃加熱")

    def curve(self, y):
        if y.lo >= 0:
            return self.load.v(y)
        if y.hi <= 0:
            return (2 * self.c / (self.g - 1)) * (
                real_power(1 + y / self.P, (self.g - 1) / (2 * self.g)) - 1
            )
        # Monotonicity in the jump, even when uncertainty crosses 0.
        return I(self.curve(I(y.lo)).lo, self.curve(I(y.hi)).hi)


@dataclass(frozen=True, slots=True)
class Incident:
    a: Fluid
    d: I

    @property
    def post(self):
        return self.a.post(self.d)

    @property
    def v(self):
        return self.a.load.v(self.d)

    @property
    def s(self):
        return self.a.speed(self.d)

    @property
    def Z(self):
        return self.a.load.z(self.d)

    @property
    def G(self):
        return (self.a.K(self.d) - self.d / 2) / (self.a.p + self.d / 2)

    def material(self, g):
        """Recalibrate p∞, cv, q using the same K, e and θ."""
        a = self.a
        P = (a.K(self.d) - (g + 1) * self.d / 2) / g
        if g.lo <= 1 or P.lo < a.p.hi or P.lo <= 0:
            raise ValueError(
                "比較する比熱比は 1 より大きく、同じ入射記録に適合する範囲で指定してください。"
            )
        pinf = P - a.p
        return Fluid(
            a.rho,
            a.p,
            g,
            pinf,
            P / ((g - 1) * a.rho * a.temp),
            (a.energy - P / (g - 1) - pinf) / a.rho,
        )

    def star(self, b, bits, branch=None):
        """Bracket the unique transmitted pressure rise (ImpactResidual)."""
        if branch is None:
            branch = sign(b.squared(self.d) - self.a.load.squared(self.d))
        if branch == 0:
            return self.d
        u, post = self.v, self.post
        low, high = (
            (Q(0), self.d.hi)
            if branch < 0
            else (self.d.lo, max(self.d.hi, b.upper(u).hi))
        )
        gain = 2 * b.z(I(high)).hi
        for _ in range(bits):
            m = (low + high) / 2
            r = post.curve(I(m) - self.d) + b.v(I(m)) - u
            if r.hi < 0:
                low = m
            elif r.lo > 0:
                high = m
            else:
                # Even if zero is enclosed, the bound is valid for each
                # admissible tuple of inputs. Keep only the intersection.
                rad = gain * abs(r).hi
                low, high = max(low, m - rad), min(high, m + rad)
                break
        x = positive(I(low, high), "透過圧")
        if sign(x - self.d) != branch:
            raise Resolution("反射の判定と圧力区間が整合しません。")
        return x

    def blind(self, alternative, bits):
        """The unique nonmatched crossing, 0 < x < d/4 (ImpactEchoRange)."""
        a, b = sorted((self.a, alternative), key=lambda f: f.g.lo)
        pa, pb = a.post(self.d), b.post(self.d)
        lo, hi = Q(0), self.d.hi / 4

        def gap(x):
            y = I(x) - self.d
            return pa.curve(y) - pb.curve(y)

        # response_b − response_a changes from positive to negative.
        if gap(lo).lo <= 0 or gap(hi).hi >= 0:
            raise Resolution("共通圧力の両端の符号を確定できません。")
        for _ in range(bits):
            m = (lo + hi) / 2
            r = gap(m)
            if r.lo > 0:
                lo = m
            elif r.hi < 0:
                hi = m
            else:
                # Do not use the monotone star bound for a difference
                # of responses. Retain the last two strict sign witnesses.
                break
        x = I(lo, hi)
        if x.lo <= 0 or x.hi >= self.d.lo / 4 or x.width * 2 ** (bits - 8) > self.d.hi:
            raise Resolution("二物性の共通圧力を十分に絞り込めません。")
        return x, self.v - self.post.curve(x - self.d)


@dataclass(frozen=True, slots=True)
class Wave:
    source: Incident
    post: Fluid
    out: Fluid
    pressure: I
    speed: I
    mode: int
    rear: I
    tip: I
    fan_mass: I
    fan_energy: I
    thermal_rate: I
    irreversible: I

    @classmethod
    def make(cls, source, x, u):
        """Follow the reflected wave to the new constant state."""
        a = source.post
        y = x - source.d
        mode = 0 if x is source.d else sign(y)
        if mode >= 0:
            y = y if mode else ZERO
            rear = source.v - a.speed(y)
            return cls(
                source,
                a,
                a.post(y),
                x,
                u,
                mode,
                rear,
                rear,
                ZERO,
                ZERO,
                a.inp(y),
                a.heat(y),
            )
        P = source.a.P + x
        g = a.g
        ratio = P / a.P
        rho = a.rho * real_power(ratio, 1 / g)
        c = a.c * real_power(ratio, (g - 1) / (2 * g))
        out = replace(a, rho=rho, p=source.a.p + x)
        rear = source.v - a.c
        tip = u - c
        positive(tip - rear, "膨張扇の開き")
        mass = positive(a.rho * a.c - rho * c, "膨張扇の質量増加率")
        # ImpactStorageFan.fanStorage, including shift and reference energy.
        fan = (
            (a.P * a.c - P * c) * (g + 1) / ((3 * g - 1) * (g - 1))
            + a.pinf * (tip - rear)
            + a.q * mass
        )
        thermal = -a.c * a.energy + fan + c * out.energy
        positive(-thermal, "膨張仕事の絶対値")
        return cls(source, a, out, x, u, mode, rear, tip, mass, fan, thermal, ZERO)


@dataclass(frozen=True, slots=True)
class Run:
    gas: Wave
    liquid: Wave
    Z: I
    c: I
    rho: I
    J: I
    start: I
    arrival: I
    back: I
    finish: I
    left: I
    right: I
    depth: I
    bits: int

    @property
    def span(self):
        return self.finish - self.start

    @property
    def tail(self):
        return self.finish - self.arrival

    @property
    def mass(self):
        return self.liquid.source.a.rho * self.depth

    @property
    def steel(self):
        return self.rho * (self.right - self.depth)


def incident(p):
    a = Fluid(p["gas_density"], p["pressure"], p["gamma"], p["offset"], ONE, ZERO)
    a = replace(a, q=p["energy"] - a.energy / a.rho, cv=a.temp / p["temperature"])
    d = a.A * (p["shock_mach"] ** 2 - 1) / a.B if p["drive"] == "mach" else p["jump"]
    return Incident(a, d)


def speed_squares(gas, load, x):
    """Squared piston and receiver velocities, rational at rational data."""
    return gas.d**2 / gas.a.load.squared(gas.d), x**2 / load.squared(x)


def compression_sign(gas, load, x, g):
    """Sign of response minus receiver speed, x >= d.

    sqrt(A) - sqrt(B) - sqrt(C) has the sign of A-B-C-2sqrt(BC).
    Test the unsquared sign before the final rational comparison.
    """
    A, B = speed_squares(gas, load, x)
    C = (x - gas.d) ** 2 / (gas.post.rho * (gas.a.K(gas.d) - gas.d + (g + 1) * x / 2))
    gap = A - B - C
    if gap.hi < 0:
        return -1
    if gap.lo >= 0:
        # Only the sign is needed. Compare bounded products of rational
        # endpoints without storing the squared difference as an interval.
        # All three factors are nonnegative on the compression branch.
        low = gap.lo * gap.lo
        high = gap.hi * gap.hi
        least = 4 * B.lo * C.lo
        most = 4 * B.hi * C.hi
        if high < least:
            return -1
        if low > most:
            return 1
        if low == high == least == most:
            return 0
    return None


def _perfect_root(n, k):
    """Exact k-th root of a positive integer, or None. No trial factorization."""
    if n == 1 or k == 1:
        return n
    bits = n.bit_length()
    if k >= bits:
        return None
    if k == 2:
        r = isqrt(n)
        return r if r * r == n else None
    low, high = 1, 1 << ((bits + k - 1) // k)
    while high - low > 1:
        mid = (low + high) // 2
        m = mid**k
        if m == n:
            return mid
        if m < n:
            low = mid
        else:
            high = mid
    return None


def _release_equality(a, b, ratio, exponent):
    """Decide 1 + √a − √b = ratio^(exponent/2) for positive rational
    a, b and ratio, exponent strictly between 0 and 1.

    See Degree.release_test. At equality either b=1 or both roots must be
    rational. Squaring the positive side leaves a rational, so if exponent
    is p/q in lowest terms the ratio has a rational q-th root. We test its
    denominator first. Even a huge q takes at most one bit-length check
    when it exceeds the size of the input.
    """
    p, q = exponent.numerator, exponent.denominator
    den = _perfect_root(ratio.denominator, q)
    if den is None:
        return False
    num = _perfect_root(ratio.numerator, q)
    if num is None:
        return False
    target = Q(num, den) ** p
    if b == 1:
        return a == target
    x, y = I(a).sqrt(), I(b).sqrt()
    if x.width or y.width:
        return False
    z = 1 + x.lo - y.lo
    return z > 0 and z**2 == target


def exact_release(gas, load, x, g):
    """Exact equality for rational release data. No witness for interval data."""
    if g <= 1 or x.lo <= 0 or x.hi >= gas.d.lo:
        return False
    a, b = speed_squares(gas, load, x)
    ref = gas.a.K(gas.d) + (g - 1) * gas.d / 2
    c2 = 4 * ref / ((g - 1) ** 2 * gas.post.rho)
    u, v = a / c2, b / c2
    ratio = 1 + g * (x - gas.d) / ref
    if u.width or v.width or ratio.width or not 0 < ratio.lo < 1:
        return False
    return _release_equality(u.lo, v.lo, ratio.lo, (g - 1) / Q(g))


def fixed_match(gas, load, x, Z):
    """Resolve a fixed solid impedance match before the second solve."""
    if not x.width:
        return x
    target = (Z**2 - load.C) / load.B
    if target.width or not x.lo <= target.lo <= x.hi:
        return x
    g = gas.a.g.lo
    match = (
        compression_sign(gas, load, target, g) == 0
        if target.lo >= gas.d.hi
        else exact_release(gas, load, target, g)
    )
    return target if match else x


def build(p, bits):
    gas = incident(p)
    base = Fluid(
        p["density"],
        p["pressure"],
        p["liquid_gamma"],
        p["liquid_offset"],
        p["capacity"],
        ZERO,
    )
    if p["receiver"] == "blind":
        a = gas.material(p["alternative"])
        if a.g == gas.a.g:
            raise ValueError("同じ比熱比の組には共通圧力を一つに定められません。")
        x, u = gas.blind(a, bits)
        base = replace(base, rho=(x / u) ** 2 / base.K(x))
    elif p["receiver"] == "ratio":
        k = p["ratio"]
        base = replace(base, rho=k**2 * gas.a.load.squared(gas.d) / base.K(gas.d))
        x = gas.star(base.load, bits, sign(k - 1))
        u = base.load.v(x)
    else:
        x = gas.star(base.load, bits)
        u = base.load.v(x)
    if p["plate"] == "fixed" and p["receiver"] != "blind":
        x = fixed_match(gas, base.load, x, p["solid_speed"] * p["solid_density"])
        u = base.load.v(x)
    water = Incident(base, x)
    first = Wave.make(gas, x, u)
    if p["plate"] == "ratio":
        m = p["solid_ratio"]
        Z = m * water.Z
        y = water.star(Load(Z**2, ZERO), bits, sign(m - 1))
        v = y / Z
        c = v + p["margin"]
        rho = Z / c
    else:
        c, rho = p["solid_speed"], p["solid_density"]
        Z = c * rho
        y = water.star(Load(Z**2, ZERO), bits)
        v = y / Z
    second = Wave.make(water, y, v)
    J = 1 - v / c
    if J.hi <= 0:
        raise ValueError(
            "固体の変形勾配の行列式が非正です。縦波速度または密度を上げてください。"
        )
    positive(J, "固体の体積比")
    D = p["depth"]
    arrival = D / water.s
    delay = positive((D - u * arrival) / (u - second.rear), "反射波が戻るまでの時間")
    start = -p["lead"]
    dt = p["fraction"] * delay
    finish = arrival + dt
    left = smaller(gas.s * start, first.rear * finish) - p["pad"]
    right = D + c * dt + p["pad"]
    return Run(
        first,
        second,
        Z,
        c,
        rho,
        J,
        start,
        arrival,
        arrival + delay,
        finish,
        left,
        right,
        D,
        bits,
    )


def confirm(residual, name):
    if not residual.lo <= 0 <= residual.hi:
        raise ArithmeticError(f"{name}の独立評価が一致しません。")
    return abs(residual)


def attenuate(rate):
    """Enclose exp(-rate), also beyond the decimal exponent range.

    The lower endpoint may be zero. Strict ordering is decided in
    log coordinates, independently of this representational limit.
    """
    positive(rate, "減衰指数")
    if rate.hi > 2200:
        return I(0, I(-min(rate.lo, Q(2200))).exp().hi)
    return (-rate).exp()


def budget(p, r):
    """Evaluate both endpoint storage and independent boundary/work terms."""
    a, b = r.gas, r.liquid
    g, w = a.source, b.source
    span, dt = r.span, r.tail
    deficit = b.fan_mass * dt**2 / 2
    exposure = r.mass * span - deficit
    positive(exposure - r.mass * span / 2, "粘性の有効質量時間の余裕")
    u2 = 2 * r.mass * p["drift"] ** 2
    drag = u2 * (1 - attenuate(2 * span))
    viscous = 4 * exposure * p["nu"] * p["shear"] ** 2
    slip = 4 * exposure * p["nu"] * p["shear"] * p["slip"]
    solid_rise = span * p["damping"] * p["rate"] ** 2
    solid = 4 * r.steel * solid_rise
    events = {
        "incident": -4 * r.start * g.a.heat(g.d),
        "gas_echo": 4 * r.finish * a.irreversible,
        "transmitted": 4 * r.arrival * w.a.heat(w.d),
        "liquid_echo": 4 * dt * b.irreversible,
    }
    heat = {
        "shock": sum(events.values()),
        "drag": drag,
        "viscous": viscous,
        "solid": solid,
        "slip": slip,
    }
    for k, amount in heat.items():
        positive(amount, k)
    gas_start = g.s * (a.post.energy - g.a.energy)
    gas_end = a.rear * a.post.energy + a.fan_energy + (a.speed - a.tip) * a.out.energy
    storage = (
        4
        * (
            r.finish * gas_end
            - r.start * gas_start
            + r.arrival * w.a.inp(w.d)
            + dt * (b.thermal_rate + w.a.p * b.speed)
        )
        + solid
    )
    # Re-evaluate from actual slab lengths at the two times. The
    # uncompressed solid has unit specific caloric energy at start.
    first = 4 * (
        (g.s * r.start - r.left) * a.post.energy
        - g.s * r.start * g.a.energy
        + r.depth * w.a.energy
        + r.steel
    )
    last = 4 * (
        (a.rear * r.finish - r.left) * a.post.energy
        + a.fan_energy * r.finish
        + (a.speed - a.tip) * r.finish * a.out.energy
        + (r.depth + b.rear * dt - a.speed * r.finish) * b.post.energy
        + b.fan_energy * dt
        + (b.speed - b.tip) * dt * b.out.energy
        + (r.right - r.depth - r.c * dt) * r.rho * (1 + solid_rise)
        + (r.c - b.speed) * dt * (r.rho * (1 + solid_rise) + w.a.p * (1 - r.J)) / r.J
    )
    exterior = -4 * span * g.v * a.post.energy + drag + viscous + slip
    reversible = (
        4
        * (
            -r.start * g.a.inp(g.d)
            + r.finish * a.thermal_rate
            + r.arrival * w.a.inp(w.d)
            + dt * (b.thermal_rate + w.a.p * b.speed)
        )
        - heat["shock"]
    )
    net = sum(heat.values())
    return {
        **heat,
        **events,
        "initial": first,
        "final": last,
        "storage": storage,
        "total": net,
        "exterior": exterior,
        "work": reversible,
        "mass_time": exposure,
        "fan_deficit": deficit,
        "endpoint_defect": confirm(last - first - storage, "端点エネルギー"),
        "closure": confirm(storage + exterior - reversible - net, "熱収支"),
    }


def band(rho1, rho2, u, H, f):
    """Collapse only the axial momentum of the mixed cell on each sheet."""
    L, R = H * f, H * (1 - f)
    a, b = rho1 * L, rho2 * R
    cost = 2 * a * b / (a + b) * u**2
    peak = 2 * H * rho1 * rho2 / (rho1.sqrt() + rho2.sqrt()) ** 2 * u**2
    # Independent computation, subtracting mean kinetic energy.
    direct = 2 * (a * u**2 - (a * u) ** 2 / (a + b))
    confirm(direct - cost, "波面の未解像運動エネルギー")
    return cost, peak


def discretize(p, r, q):
    """Hybrid endpoint measurement, not a black-box 3-D FV simulation.

    Retain all transverse second moments and the smooth bulk exactly.
    Collapse one initial and one terminal band. Replace the exactly
    integrated resistance term with a stopped backward Euler path.
    """
    g = r.gas.source
    H0 = smaller(g.s * r.start - r.left, -g.s * r.start) / p["bands"]
    H1 = (
        smaller((r.c - r.liquid.speed) * r.tail, r.right - r.depth - r.c * r.tail)
        / p["bands"]
    )
    positive(H0, "初期の波面セル幅")
    positive(H1, "終端の波面セル幅")
    b0, c0 = band(g.post.rho, g.a.rho, g.v, H0, p["front_start"])
    b1, c1 = band(r.rho / r.J, r.rho, r.liquid.speed, H1, p["front_end"])
    n = p["steps"]
    h = r.span / n
    u2 = 2 * r.mass * p["drift"] ** 2
    beta = (1 + h**2 / (1 + h)) / (1 + h)
    # Scalar powers via log avoid denominators growing linearly with n.
    continuous_rate = 2 * r.span
    be_rate = 2 * n * (1 + h).log()
    stopped_rate = -2 * n * beta.log()
    time_gap = positive(continuous_rate - be_rate, "時間離散化による減衰指数の減少")
    stop_gap = positive(be_rate - stopped_rate, "反復停止による減衰指数の減少")
    be2 = u2 * attenuate(be_rate)
    z2 = u2 * attenuate(stopped_rate)
    space = b1 - b0
    time = -be2 * (1 - attenuate(time_gap))
    iteration = -z2 * (1 - attenuate(stop_gap))
    error = space + time + iteration
    inc = q["final"] + b1 - (q["initial"] + b0) - q["drag"] + (u2 - z2)
    measured = inc + q["exterior"] - q["work"]
    # Signed enclosure, so no addition of two independent spatial peaks.
    time_cap = u2 * h
    iteration_cap = 2 * u2 * h
    cap = c0 + time_cap + iteration_cap
    bound = I(max(cap.lo, c1.lo), max(cap.hi, c1.hi))
    if error.lo < -cap.hi or error.hi > c1.hi:
        raise Resolution("数値誤差の符号付き上限を確認できません。")
    # With the two subcell positions hidden, every shift in [-c0,c1]
    # occurs. Subtract the unique minimax constant (Hybrid.registration).
    lag = time + iteration
    correction = lag + (c1 - c0) / 2
    radius = (c1 + c0) / 2
    recovered = measured - correction
    guaranteed = recovered + I(-radius.hi, radius.hi)
    confirm(q["total"] - guaranteed, "波面位置を使わない加熱復元")
    return {
        "attained_lower": lag - c0,
        "attained_upper": lag + c1,
        "correction": correction,
        "corrected": recovered,
        "minimax_radius": radius,
        "recovered": guaranteed,
        "width_start": H0,
        "width_end": H1,
        "bias_start": b0,
        "bias_end": b1,
        "peak_start": c0,
        "peak_end": c1,
        "space": space,
        "time": time,
        "iteration": iteration,
        "error": error,
        "time_cap": time_cap,
        "iteration_cap": iteration_cap,
        "error_lower": -cap,
        "error_upper": c1,
        "error_cap": bound,
        "time_step": h,
        "time_log_gap": time_gap,
        "stop_log_gap": stop_gap,
        "stopped_drag": u2 - z2,
        "be_drag": u2 - be2,
        "measured": measured,
        "increment": inc,
        "defect_eight": confirm(
            measured - q["total"] - error, "五つの加熱と三つの誤差"
        ),
    }


def working_bits(bits):
    """Increase guard precision on retries for near-coincident branches."""
    return min(1024, bits + max(92, bits - 44))


def evaluate(params, supplement=None):
    """Rebuild from scratch when a cancellation needs more guard bits."""
    p = {k: value(v) if type(v) is float else v for k, v in params.items()}
    for bits in (132, 236, 392, 632):
        try:
            with precision(working_bits(bits)):
                r = build(p, bits)
                q = budget(p, r)
                q.update(discretize(p, r, q))
                if any(
                    q[k].hi > Q(1, 10**22)
                    for k in ("closure", "endpoint_defect", "defect_eight")
                ):
                    raise Resolution("収支式を十分な精度で確認できません。")
                extra = supplement(p, r, q) if supplement else None
                return r, q, extra
        except (Resolution, ZeroDivisionError) as exc:
            why = str(exc)
    raise ValueError(why + " 入力値の間隔と物性の指定を確認してください。")
