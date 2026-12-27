#!/usr/bin/env python3
"""Checked-arithmetic implementation of the Interaction scan for the Fan family.

Supply a JSON object from a path or stdin. Numbers must be integers or quoted
fractions. Run with --example for a disconnected feasible set. The real-number
formula is proved in Lean. The Python translation is tested separately.
"""
import argparse
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import total_ordering
import json
from math import isqrt
from pathlib import Path
import sys


EXAMPLE = dict(lo=2, hi=4, count=1, exposure=[[0, 1]], epsilon="19/490", eta=0,
               alpha="3/7", shifts="5/4", method=1, steps=["1/224", "1/224"],
               A="9/196", C="1/35")
BLIND_EXAMPLE = dict(EXAMPLE, count=2, exposure={"min": "11/1456", "max": "1/112"},
                     epsilon=0, steps=["1/112"], A="13/245", C="22/245")
KEYS = ("compression", "shock", "friction", "space", "time", "iterate")


def number(value):
    if type(value) not in (int, str, Q):
        raise ValueError("use integers or quoted fractions")
    return Q(value)


def sign(x):
    return int(x > 0) - int(x < 0)


def root_sign(a, b, d):
    """Sign of a + b sqrt(d) without rounding or a square-root operation."""
    if not b or not d:
        return sign(a)
    if not a or sign(a) == sign(b):
        return sign(b)
    return sign(a) * sign(a*a - b*b*d)


@total_ordering
@dataclass(frozen=True, eq=False)
class Surd:
    """One rational plus one square root. Only comparison needs two fields."""

    a: Q
    b: Q = Q(0)
    d: Q = Q(0)
    __hash__ = None

    def __post_init__(self):
        a, b, d = map(number, (self.a, self.b, self.d))
        if d < 0:
            raise ValueError("negative radicand")
        if not b:
            d = Q(0)
        u, v = isqrt(d.numerator), isqrt(d.denominator)
        if u*u == d.numerator and v*v == d.denominator:
            a += b*Q(u, v)
            b = d = Q(0)
        object.__setattr__(self, "a", a)
        object.__setattr__(self, "b", b)
        object.__setattr__(self, "d", d)

    def compare(self, other):
        # Compare u=(a-a')+b sqrt(d) to v=b' sqrt(d'). Squaring is safe
        # only after checking their signs. The difference u²-v² has one root.
        y = as_surd(other)
        a, b, d = self.a - y.a, self.b, self.d
        if d == y.d:
            return root_sign(a, b-y.b, d)
        u, v = root_sign(a, b, d), sign(y.b)
        if u != v:
            return sign(u-v)
        return u * root_sign(a*a + b*b*d - y.b*y.b*y.d, 2*a*b, d)

    def __eq__(self, other):
        if not isinstance(other, (int, Q, Surd)) or isinstance(other, bool):
            return NotImplemented
        return self.compare(other) == 0

    def __lt__(self, other):
        return self.compare(other) < 0

    def same_field(self, other):
        y = as_surd(other)
        if self.d and y.d and self.d != y.d:
            raise ArithmeticError("distinct root fields in a single row")
        return y, self.d or y.d

    def __add__(self, other):
        y, d = self.same_field(other)
        return Surd(self.a+y.a, self.b+y.b, d)

    __radd__ = __add__

    def __neg__(self):
        return Surd(-self.a, -self.b, self.d)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        y, d = self.same_field(other)
        return Surd(self.a*y.a + self.b*y.b*d, self.a*y.b + self.b*y.a, d)

    __rmul__ = __mul__

    def __truediv__(self, other):
        y, d = self.same_field(other)
        det = y.a*y.a - y.b*y.b*d
        return self * Surd(y.a/det, -y.b/det, d)

    def __abs__(self):
        return self if self >= 0 else -self

    def bounds(self, precision):
        """Rational outward bounds, including exact rationals."""
        if not self.d:
            return Interval(self.a, self.a)
        # Account for the coefficient to bound error in the value itself.
        scale = (1 + abs(self.b)//1) * 10**precision
        root = isqrt(self.d.numerator * scale**2 // self.d.denominator)
        return self.a + self.b * Interval(Q(root, scale), Q(root+1, scale))

    def export(self):
        if not self.d:
            return str(self.a)
        return dict(a=str(self.a), b=str(self.b), d=str(self.d))


def as_surd(x):
    return x if isinstance(x, Surd) else Surd(x)


@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q

    def __post_init__(self):
        if self.lo > self.hi:
            raise ArithmeticError("reversed enclosure")

    def __add__(self, other):
        z = enclosure(other)
        return Interval(self.lo + z.lo, self.hi + z.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        z = enclosure(other)
        products = [a*b for a in (self.lo, self.hi) for b in (z.lo, z.hi)]
        return Interval(min(products), max(products))

    __rmul__ = __mul__

    def mid(self):
        return (self.lo+self.hi)/2

    def export(self):
        return [str(self.lo), str(self.hi)]


def enclosure(x):
    return x if isinstance(x, Interval) else Interval(Q(x), Q(x))


def log_bounds(t, precision):
    """Alternating series with next-term enclosure on the physical window."""
    if not (0 <= t < 1):
        raise ValueError("log expansion requires 0 <= t < 1")
    total, power, k = Q(0), t, 1
    while True:
        other = total + power/k
        if abs(power)*10**precision <= k:
            return Interval(min(total, other), max(total, other))
        total, power, k = other, -t*power, k+1


def standard_roots(a, b, c):
    """Roots of a*z^2 - b*z + c with positive a."""
    if a <= 0:
        raise ArithmeticError("nonpositive quadratic leading coefficient")
    disc = b*b-4*a*c
    if disc < 0:
        return None
    return Surd(b/(2*a), -Q(1)/(2*a), disc), Surd(b/(2*a), Q(1)/(2*a), disc)


def roots(n, c):
    """Roots of d(d-4n) - c(d+4n). None means strictly positive."""
    return standard_roots(Q(1), 4*n+c, -4*n*c)


def share(d):
    """Share of pressure excess d, equal to rate(1+d) in the Lean model."""
    return d*d/(d+4)


def piece(intervals, roots_pair, shift):
    """Exclude only the open interval between distinct real roots."""
    if roots_pair is None or roots_pair[0] == roots_pair[1]:
        return intervals
    u, v = shift+roots_pair[0], shift+roots_pair[1]
    parts = []
    for a, b in intervals:
        if a <= u:
            parts.append((a, min(b, u)))
        if v <= b:
            parts.append((max(a, v), b))
    return parts


def scan(n, lo, hi, x, y, e, gain=None):
    """Yield a feasible row interval and four extremal candidates at a time.

    For known exposure, normalize observations and error by 4 W first.
    For unknown exposure leave them raw, and pass the range of 1/(4 W)
    as gain. In that case both measured coordinates must be nonnegative.
    Closed singleton components are retained even between touching gaps.
    """
    lo, hi, x, y, e = map(number, (lo, hi, x, y, e))
    if type(n) is not int or n < 1 or not 1 < lo <= hi or e < 0:
        raise ValueError("invalid scan parameters")
    s, c = x+y, x-y
    if gain is None:
        base, upper = c-e, -c-e
        start, end = s-e, s+e
    else:
        g, h = map(number, gain)
        if not (0 < g <= h and x >= 0 and y >= 0):
            raise ValueError("unknown exposure needs positive bounds and nonnegative channels")
        if y+e == 0:
            return

        def cut(q):
            if q >= 0:
                return q*g, q/(s+e)
            return q*h, max(Q(-1), q/(s-e)) if s > e else Q(-1)

        base, slope = cut(c-e)
        upper, upper_slope = cut(-c-e)
        start, end = (s-e)*g, (s+e)*h
        if 1+upper_slope > 0:
            end = min(end, 4*n*(1-upper_slope)/(1+upper_slope))
    mean = roots(n, -upper)
    if mean is None:
        return
    l, h = lo-1, hi-1
    start, end = max(Surd(start), mean[0]), min(Surd(end), mean[1])
    if start > end or start > n*h or end < n*l:
        return

    for k in range(n):
        m = n-1-k
        d0, b = k*h+m*l, k*share(h)+m*share(l)
        left, right = max(start, Surd(d0+l)), min(end, Surd(d0+h))
        if left > right:
            continue
        contrast = 2*b-d0
        intervals = piece([(left, right)], roots(1, base-contrast), d0)
        if gain is not None:
            v0 = contrast-slope*d0
            tilted = standard_roots(1-slope, 4*(1+slope)-v0, 4*v0)
            intervals = piece(intervals, tilted, d0)
        for a, z in intervals:
            points = []
            for d in (a, z):
                low_cut = base if gain is None else max(Surd(base), slope*d)
                high_cut = upper if gain is None else max(Surd(upper), upper_slope*d)
                low = max(n*share(d/n), (d+low_cut)/2)
                high = min(b+share(d-d0), (d-high_cut)/2)
                if low > high:
                    raise ArithmeticError("empty section in an admitted row")
                for u in (low, high):
                    points.append((u, d-u, d))
            yield (a, z), points


def exposure(value, delta):
    if isinstance(value, list):
        w = Q(0)
        for item in value:
            if not isinstance(item, list) or len(item) != 2:
                raise ValueError("each exposure entry must be [time, weight]")
            u, weight = map(number, item)
            if not (0 <= u <= delta and weight >= 0):
                raise ValueError("invalid exposure sample")
            w += weight * (delta + u/2)
    else:
        w = number(value)
    if w <= 0:
        raise ValueError("exposure must be positive")
    return w


def schedule(n, lo, hi, delta, alpha, steps, method):
    """Return the common energy scale and factors for the monitored solve."""
    m = 3*(hi+1)
    reserve = 10 + 16*(1 + hi*(hi+3)/(2*(lo-1)**2))
    mean = ((2 + 4*delta + m/2 + Q(1, 6) + alpha**2*m**3/6)/(m+1)
            + (m*reserve+1)/(4*(m+1)) + Q(1, 24))
    scale = 8*n*(m+1)*mean
    time, back, trial = Q(0), Q(1), Q(1)
    for h in steps:
        time += h
        x = h/(1+time)
        back /= 1+x
        if method is not None:
            trial *= (1-(-x)**(method+1))/(1+x)
    return scale, back, (back if method is None else trial)


def data_cap(n, lo, hi, x, y, e, t):
    """The cheaper box bound proved in InteractionCertified."""
    low, high = n*(lo-1), n*(hi-1)
    u, v = n*share(lo-1), n*share(hi-1)
    a, b = min(v, max(u, x)), min(high-v, max(low-u, y))
    remaining = e - abs(a-x) - abs(b-y)
    if remaining < 0:
        raise ArithmeticError("a consistent observation missed the prior")
    return 2*t*(min(remaining, a+b-low) + min(remaining, high-a-b))


def merge_intervals(windows):
    """Merge already ordered closed intervals without filling any gaps."""
    union = []
    for a, b in windows:
        if union and union[-1][0] > a:
            raise ArithmeticError("out of order scan")
        if not union or union[-1][1] < a:
            union.append((a, b))
        else:
            union[-1] = (union[-1][0], max(union[-1][1], b))
    return union


def midrange(lo, hi, precision):
    return (lo.bounds(precision) + hi.bounds(precision))*Q(1, 2)


def encode_intervals(windows):
    return [[a.export(), b.export()] for a, b in windows]


def report(data, precision=30):
    if type(precision) is not int or precision < 1:
        raise ValueError("precision must be a positive integer")
    if not isinstance(data, dict) or set(data) != set(EXAMPLE):
        raise ValueError("expected keys " + ", ".join(EXAMPLE))
    n, method = data["count"], data["method"]
    if type(n) is not int or n <= 0:
        raise ValueError("count must be a positive integer")
    if method is not None and (type(method) is not int or method < 0):
        raise ValueError("method must be null or a nonnegative integer")
    lo, hi, eps, eta, alpha, shifts, a, c = (
        number(data[k]) for k in ("lo", "hi", "epsilon", "eta", "alpha", "shifts", "A", "C"))
    if not (1 < lo <= hi and eps >= 0 and eta >= 0 and alpha and shifts >= 0):
        raise ValueError("require 1 < lo <= hi, epsilon, eta, shifts >= 0 and alpha != 0")
    if not isinstance(data["steps"], list):
        raise ValueError("steps must be a list of nonnegative rational numbers")
    steps = list(map(number, data["steps"]))
    t = sum(steps, Q(0))
    delta = 1/(32*(1+(lo+3)/(2*(lo-1))))
    if t > delta or any(h < 0 for h in steps):
        raise ValueError("invalid schedule")
    raw_exposure = data["exposure"]
    if isinstance(raw_exposure, dict):
        if set(raw_exposure) != {"min", "max"}:
            raise ValueError("unknown exposure needs min and max")
        wmin, wmax = number(raw_exposure["min"]), number(raw_exposure["max"])
        if not 0 < wmin <= wmax:
            raise ValueError("invalid exposure bounds")
        w = dict(min=wmin, max=wmax)
        gain = (1/(4*wmax), 1/(4*wmin))
        x, y, e = a, c, eps+eta
    else:
        w = exposure(raw_exposure, delta)
        gain = None
        x, y, e = a/(4*w), c/(4*w), (eps+eta)/(4*w)
    windows = []
    lows = highs = None
    for interval, points in scan(n, lo, hi, x, y, e, gain):
        for point in points:
            if lows is None:
                lows, highs = list(point), list(point)
            for i, z in enumerate(point):
                lows[i] = min(lows[i], z)
                highs[i] = max(highs[i], z)
        windows.append(interval)
    if not windows:
        return dict(consistent=False, exposure=w, candidates=0, pressureExcess=[])
    if len(windows) > (2 if gain is None else 3)*n:
        raise ArithmeticError("too many candidate intervals")
    support = merge_intervals(windows)
    scale, back, trial = schedule(n, lo, hi, delta, alpha, steps, method)
    thin = 1/(1+t)
    offset = 4*n*t*shifts
    computed = scale*(trial-1)+offset

    def signed(d):
        return scale*(trial-1) - 4*t*(4*n+d)

    error_set = merge_intervals((signed(b), signed(a)) for a, b in reversed(support))
    if t > 0 and error_set[-1][1] >= -16*t*n:
        raise ArithmeticError("lost signed cooling inequality")
    maximum = max(abs(error_set[0][0]), abs(error_set[-1][1]))
    if gain is None:
        cap = data_cap(n, lo, hi, x, y, e, t)
        uniform = min(4*t*e, 2*t*n*(hi-lo))
    else:
        # Safe prior cap only. Unknown gain changes the global minimax problem.
        uniform = 2*t*n*(hi-lo)
        cap = min(uniform, 2*t*((x+y+e)*gain[1]-(x+y-e)*gain[0]))
    if cap > uniform:
        raise ArithmeticError("lost cap ordering")
    dmin, dmax = lows[2], highs[2]
    radius = 2*t*(dmax.bounds(precision)-dmin.bounds(precision))
    if dmin == dmax:
        radius = enclosure(0)
    radius = Interval(max(Q(0), radius.lo), min(cap, radius.hi))

    # The report is centered on the hull of the true nonlinear support.
    # Enclose the ideal real estimate first. For a rational point estimate,
    # restore the signed budget exactly and bound the resulting displacement.
    mx, my, md = (midrange(a, b, precision) for a, b in zip(lows, highs))
    pressure = n+mx+my
    weight = 8*(n+(pressure+3*n)*delta-(pressure+n)*Q(1, 2))
    friction = 4*(pressure+7*n)*t + weight*log_bounds(t, precision) - 4*t*(mx+my-md)
    shock = 4*t*mx
    space = scale*(thin-1) - 4*t*(4*n+md)
    temporal = enclosure(scale*(back-thin))
    iterate = enclosure(scale*(trial-back))
    compression = computed - (shock+friction+space+temporal+iterate)
    ideal = dict(zip(KEYS, (compression, shock, friction, space, temporal, iterate)))
    estimate = {key: z.mid() for key, z in ideal.items()}
    estimate["compression"] = computed - sum(estimate[key] for key in KEYS[1:])
    if sum(estimate.values()) != computed:
        raise ArithmeticError("signed budget failed")
    rounding = max(max(estimate[k]-v.lo, v.hi-estimate[k]) for k, v in ideal.items())
    return dict(consistent=True, exposure=w, candidates=4*len(windows),
                pressureExcess=encode_intervals(support), signedIntervals=encode_intervals(error_set),
                absoluteMaximum=maximum.export(), minimaxRadiusEnclosure=radius.export(),
                dataCap=cap, uniformCap=uniform, estimates=estimate, computed=computed,
                signedEstimate=sum(estimate[k] for k in KEYS[3:]),
                roundingAllowance=rounding, jointUpper=radius.hi+rounding)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("input", nargs="?", default="-", help="input JSON path, or - for stdin")
    examples = cli.add_mutually_exclusive_group()
    examples.add_argument("--example", action="store_true")
    examples.add_argument("--blind-example", action="store_true")
    cli.add_argument("--precision", type=int, default=30, help="working decimal places for enclosures")
    args = cli.parse_args()
    try:
        if args.example:
            data = EXAMPLE
        elif args.blind_example:
            data = BLIND_EXAMPLE
        else:
            raw = sys.stdin.read() if args.input == "-" else Path(args.input).read_text(encoding="utf8")
            data = json.loads(raw)
        print(json.dumps(report(data, args.precision), default=str, indent=2))
    except (ValueError, ArithmeticError, OSError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
