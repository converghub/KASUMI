"""Set-valued recovery from one calibration shot and two pressure gauges.

These are two runs with different liquid densities. The gauges see the
first contact pressure rises, not the two contacts of a single run.
Intersections retain unresolved subintervals. Extreme energies bound
the *incident* contribution only. No unknown γ is used to prune them.
"""

from dataclasses import dataclass, replace
from fractions import Fraction
from functools import lru_cache

from .impact_core import (
    Incident,
    compression_sign,
    confirm,
    exact_release,
    positive,
    real_power,
    speed_squares,
)
from .impact_interval import I, shifted_root


def calibrated_heat(gas, g):
    """Continuous extension of the per-area, per-time loss to [1, G]."""
    a, d = gas.a, gas.d
    r = a.r(d)
    factor = gas.s * a.K(d) / (2 * r**2)
    if g == 1:
        F = r**2 - 1 - 2 * r * r.log()
    else:
        F = (
            ((g + 1) * r - (g - 1)) - ((g + 1) - (g - 1) * r) * real_power(r, I(g))
        ) / (g * (g - 1))
    return positive(factor * F, "比熱比に対する入射加熱")


def response(gas, x):
    """At fixed rise x > 0 evaluate the calibrated gas response in γ."""
    a, d = gas.a, gas.d
    K, rho, u = a.K(d), gas.post.rho, gas.v
    if x >= d.hi:

        def compress(g):
            return u - (x - d) / (rho * (K - d + (g + 1) * x / 2)).sqrt()

        return compress
    M = K - d / 2

    def release(g):
        sound = ((M + g * d / 2) / rho).sqrt()
        ratio = (M + g * (x - d / 2)) / (M + g * d / 2)
        if g == 1:
            return u - sound * ratio.log()
        return u + 2 * sound * (1 - real_power(ratio, I((g - 1) / (2 * g)))) / (g - 1)

    return release


def merge(bands):
    """A sorted union of closed outer approximations."""
    out = []
    for cell in bands:
        if out and out[-1].hi >= cell.lo:
            out[-1] = I(out[-1].lo, max(cell.hi, out[-1].hi))
        else:
            out.append(cell)
    return out


def clip(gas, load, bands, x, above, depth=42):
    """Enclose γ where pressure is >= x (or <= x when above=False).

    Monotonicity of the Riemann residual in pressure reduces the test
    to comparing the gas response and liquid velocity at x. On release
    the response is convex in γ. The chord gives an upper bound and
    adjacent secants, extended *outside* their intervals, lower bounds.
    Compression is increasing. Only a strict disjoint sign may discard
    a cell. Unknown signs at the resolution limit remain admissible.
    """
    if not bands or x <= 0:
        return bands if above else []
    u = load.v(I(x))
    f = response(gas, x)
    cap = gas.G.hi

    @lru_cache(maxsize=4096)
    def at(g):
        return f(g) - u

    out = []
    stack = [(b, 0) for b in reversed(bands)]
    while stack:
        cell, level = stack.pop()
        l, r, h = cell.lo, cell.hi, cell.width
        L, R = at(l), at(r)
        if x >= gas.d.hi:
            bounds = I(L.lo, R.hi)
        else:
            lo = None
            # For convex f and t in [0,1],
            # f(l+t h) >= f(l) + t [f(l)−f(l−h)] and its reflection.
            if l - h >= 1:
                lo = L.lo + min(0, L.lo - at(l - h).hi)
            if r + h <= cap:
                a = R.lo + min(0, R.lo - at(r + h).hi)
                lo = a if lo is None else max(a, lo)
            if lo is None:
                # A physical bound also covers an unsplit root interval.
                lo = (gas.v - u).lo
            bounds = I(lo, max(L.hi, R.hi))
        if not above:
            bounds = -bounds
        if bounds.hi < 0:
            continue
        if (
            bounds.lo >= 0
            or level >= depth
            or h == 0
            or at.cache_info().misses >= 1024
            or x == gas.d.hi
        ):
            out.append(cell)
        else:
            stack.extend(((I(cell.mid, r), level + 1), (I(l, cell.mid), level + 1)))
    return merge(out)


@dataclass(frozen=True)
class Cut:
    """Exact algebraic endpoint a + sqrt(b) in a compression inversion."""

    a: Fraction
    b: Fraction = Fraction(0)

    def compare(self, other):
        if self.a < other.a:
            return -other.compare(self)
        # Both sides of (a-a') + sqrt(b) ? sqrt(b') are nonnegative.
        gap = self.a - other.a
        left = gap**2 + self.b - other.b
        right = 4 * gap**2 * self.b
        if left < 0:
            return (right > left**2) - (right < left**2)
        return int(left > 0 or right > 0)

    def enclosure(self):
        return shifted_root(self.a, self.b)


def constraints(load, reading, error):
    if error.lo < 0:
        raise ValueError("測定誤差の上限は非負で指定してください。")
    return [
        (load, reading.lo - error.hi, True),
        (load, reading.hi + error.hi, False),
    ]


def compress_cut(gas, load, x):
    # For x>d, solve sqrt(A)-sqrt(B)=(x-d)/sqrt(ρ'*(K-d+(γ+1)x/2)).
    # Rationalize the square of the velocity difference before taking
    # any square root, leaving exactly one nonnegative radical.
    a, b = speed_squares(gas, load, I(x))
    assert not a.width and not b.width and a.lo > b.lo
    d, k = gas.d.lo, gas.a.K(gas.d).lo
    gain = 2 * (x - d) ** 2 / (x * gas.post.rho.lo * (a.lo - b.lo) ** 2)
    return Cut(gain * (a.lo + b.lo) - 2 * (k - d) / x - 1, 4 * gain**2 * a.lo * b.lo)


def reduce_tests(gas, tests):
    """Intersect all algebraic pressure half spaces *before* rounding.

    Return the real hull enclosure (None for empty) and the remaining
    constraints, principally release tests. Exclude γ=1, and γ=G when
    the initial pressure vanishes. Their limits still enclose other bands.
    """
    lo, hi = Cut(Fraction(1)), Cut(gas.G.hi)
    deferred = []
    d = gas.d
    for load, x, above in tests:
        if x <= 0:
            if not above:
                return None, []
            continue
        branch = load.squared(d) - gas.a.load.squared(d)
        if x <= d.lo and branch.lo >= 0:
            if not above:
                if x < d.lo or branch.lo > 0:
                    return None, []
                if branch.hi > 0:
                    deferred.append((load, x, above))
            continue
        if x >= d.hi and branch.hi <= 0:
            if above:
                if x > d.hi or branch.hi < 0:
                    return None, []
                if branch.lo < 0:
                    deferred.append((load, x, above))
            continue
        if x <= d.hi or d.width or load.C.width or load.B.width or gas.G.width:
            deferred.append((load, x, above))
            continue
        sign1 = compression_sign(gas, load, I(x), Fraction(1))
        sign2 = compression_sign(gas, load, I(x), gas.G.hi)
        if sign1 is None or sign2 is None:
            deferred.append((load, x, above))
            continue
        if (above and sign2 < 0) or (not above and sign1 >= 0):
            return None, []
        if (above and sign1 >= 0) or (not above and sign2 <= 0):
            continue
        v = compress_cut(gas, load, x)
        if above and v.compare(lo) > 0:
            lo = v
        if not above and v.compare(hi) < 0:
            hi = v
    if lo.compare(hi) > 0 or (gas.a.p.hi == 0 and lo.compare(Cut(gas.G.hi)) >= 0):
        return None, []
    return I(lo.enclosure().lo, hi.enclosure().hi), deferred


def feasible_point(gas, test, g):
    load, x, above = test
    if x <= 0:
        return above
    if x >= gas.d.hi:
        s = compression_sign(gas, load, I(x), g)
        if s is not None:
            return s >= 0 if above else s <= 0
    v = response(gas, x)(g) - load.v(I(x))
    if v.lo >= 0 if above else v.hi <= 0:
        return True
    return v.lo <= 0 <= v.hi and exact_release(gas, load, I(x), g)


def restrict(gas, tests, bands):
    hull, pending = reduce_tests(gas, tests)
    if hull is None:
        return [], True
    out = [
        I(max(hull.lo, b.lo), min(hull.hi, b.hi))
        for b in bands
        if hull.hi >= b.lo and hull.lo <= b.hi
    ]
    for condition in pending:
        load, x, above = condition
        out = clip(gas, load, out, x, above)
    return [
        b for b in out if b.hi > 1 and (gas.a.p.lo > 0 or b.lo < gas.G.hi)
    ], not pending


def filter_gauge(gas, load, bands, reading, error):
    return restrict(gas, constraints(load, reading, error), bands)[0]


def bracketed(gas, tests, b):
    """Certify existence by continuity across a single active level.

    All other pressure thresholds must hold on the entire bracket.
    Monotonicity suffices on compression. A release upper test uses
    convexity of the response. A release lower test is only accepted
    here when reflection is known to be absent or compressive.
    """
    for load, x, _ in tests:
        if x <= 0:
            continue
        plus, minus = (load, x, True), (load, x, False)
        if not any(
            feasible_point(gas, plus, a) and feasible_point(gas, minus, c)
            for a, c in ((b.lo, b.hi), (b.hi, b.lo))
        ):
            continue
        for test in tests:
            other, y, above = test
            if test in (plus, minus):
                continue
            if (
                0 < y < gas.d.hi
                and above
                and (other.squared(gas.d) - gas.a.load.squared(gas.d)).lo < 0
            ):
                break
            if not all(feasible_point(gas, test, t) for t in (b.lo, b.hi)):
                break
        else:
            return True
    return False


def supported(gas, tests, bands):
    """A surviving cover alone is insufficient to confirm compatibility."""

    def physical(g):
        return 1 < g and (g < gas.G.lo or (g == gas.G.lo and gas.a.p.lo > 0))

    for b in bands:
        for g in (b.mid, b.lo, b.hi):
            if physical(g) and all(feasible_point(gas, test, g) for test in tests):
                return True
        if physical(b.lo) and physical(b.hi) and bracketed(gas, tests, b):
            return True
    return False


def recovery(gas, lead, bands):
    """Guaranteed cover, plus a center and worst-case radius for its hull."""
    losses = [
        I(calibrated_heat(gas, b.lo).lo, calibrated_heat(gas, b.hi).hi) * (4 * lead)
        for b in bands
    ]
    if not losses:
        return {"gamma": [], "heats": []}
    hull = I(losses[0].lo, losses[-1].hi)
    return {
        "gamma": bands,
        "heats": losses,
        "hull": hull,
        "center": I(hull.mid),
        "radius": I(hull.width / 2),
    }


def supplement(p, r, q):
    a = r.gas.source
    b = r.liquid.source.a
    xp = r.gas.pressure
    k = p["sweep"]
    other = replace(b, rho=b.rho * k**2)
    yp = a.star(other.load, r.bits)
    simulated = p["observation"] == "simulate"
    x, y = (xp, yp) if simulated else (p["gauge1"], p["gauge2"])
    base = [I(1, a.G.hi)]
    first = constraints(b.load, x, p["noise"])
    second = constraints(other.load, y, p["noise"])
    one, _ = restrict(a, first, base)
    # A second pass with both gauges also tests old constraints at the
    # smaller scale exposed by the repeat. Do not silently accept a set
    # because it survived a finite-resolution release subdivision.
    both, algebraic = restrict(a, first + second, one)
    verified = simulated or algebraic or supported(a, first + second, both)
    rec = {
        "feasibility": "impossible"
        if not both
        else "confirmed"
        if verified
        else "unresolved",
        "reading1": x,
        "reading2": y,
        "repeat": yp,
        "density2": other.rho,
        "prior": recovery(a, p["lead"], base),
        "single": recovery(a, p["lead"], one),
        "both": recovery(a, p["lead"], both),
    }
    if simulated:
        if not any(g.lo <= a.a.g.lo <= g.hi for g in both):
            raise ArithmeticError("測定区間から入力物性が除外されました。")
        confirm(q["incident"] - rec["both"]["hull"], "入射加熱の復元")
    if p["receiver"] == "blind":
        alt = Incident(a.material(p["alternative"]), a.d)
        verify = alt.star(b.load, r.bits)
        confirm(xp - verify, "二つの気体の観測圧力")
        alt2 = alt.star(other.load, r.bits)
        heat = alt.a.heat(alt.d) * 4 * p["lead"]
        gap = abs(heat - q["incident"])
        positive(gap, "加熱差")
        separation = abs(alt2 - yp)
        if simulated and not any(g.lo <= alt.a.g.lo <= g.hi for g in one):
            raise ArithmeticError("初回測定から第二候補が除外されました。")
        rec["pair"] = {
            "gamma": alt.a.g,
            "offset": alt.a.pinf,
            "cv": alt.a.cv,
            "q": alt.a.q,
            "first": verify,
            "repeat": alt2,
            "incident": heat,
            "total": q["total"] - q["incident"] + heat,
            "gap": gap,
            "separation": separation,
            "noise_threshold": separation / 2,
            "guaranteed": separation.lo > 2 * p["noise"].hi,
        }
    return rec
