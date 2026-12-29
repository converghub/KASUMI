"""Bound cumulative heat at one target given irregular readings and an energy cap.

Repeat --sample TIME HEAT ABS_ERROR in any order. All arguments are rational
numbers in consistent time and energy units. The interval contains the target
for every compatible nonnegative rate distribution within the energy cap.
A nonempty interval need not imply feasibility or give the sharp range.
See heat_interval.lean for the mathematical inequalities.
"""
import argparse
import json
import re
import sys
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt


def number(value):
    """Avoid silently converting binary floats or expanding unbounded decimal exponents."""
    if type(value) in (Q, int):
        return Q(value)
    pattern = r"[+-]?(?:[0-9]+/[0-9]+|(?:[0-9]+\.?[0-9]*|\.[0-9]+)(?:[eE][+-]?[0-9]{1,2})?)"
    if type(value) is not str or len(value) > 128 or not re.fullmatch(pattern, value):
        raise ValueError("expected an integer, decimal or fraction (up to 128 characters)")
    try:
        return Q(value)
    except ZeroDivisionError as exc:
        raise ValueError("zero denominator") from exc


def power(x, r):
    """Outward bounds for x**r, 0 <= x <= 1, r > 0. No floating point."""
    if not (0 <= x <= 1 and r > 0):
        raise ValueError("invalid power arguments")
    if x in (0, 1) or r == 1:
        return x, x
    k, rem = divmod(r.numerator, r.denominator)
    if not rem and k * x.denominator.bit_length() <= 1024:
        return x**k, x**k

    # Work in units of 1/N. The bit count is a precision choice. Inclusion
    # only uses downward rounding at the left and upward at the right.
    bits = 112 + max(x.denominator.bit_length(), k.bit_length())
    n = 1 << bits

    def mul(a, b):
        return a[0] * b[0] // n, (a[1] * b[1] + n - 1) // n

    def root(a):
        hi = isqrt(a[1] * n)
        return isqrt(a[0] * n), hi + (hi * hi < a[1] * n)

    v, rest = divmod(x.numerator * n, x.denominator)
    base = factor = v, v + (rest != 0)
    acc = n, n
    while k:
        if k & 1:
            acc = mul(acc, factor)
        factor = mul(factor, factor)
        k >>= 1
    # The j-th fractional bit multiplies by x**(2**-j).
    for _ in range(bits):
        if not rem:
            break
        base = root(base)
        bit, rem = divmod(rem * 2, r.denominator)
        if bit:
            acc = mul(acc, base)
    if rem:
        # The omitted exponent is in (0, 2**-bits). Its factor is
        # between the last root and one, even for very small x.
        acc = mul(acc, (base[0], n))
    return Q(acc[0], n), Q(acc[1], n)


def residuals(samples, energy):
    # R(t) = energy - heat(t) is positive at finite t, and nonincreasing.
    rows = {Q(0): (energy, energy)}
    for row in samples:
        t, y, error = map(number, row)
        if t < 0 or error < 0:
            raise ValueError("negative sample time or error")
        lo, hi = rows.get(t, (Q(0), energy))
        rows[t] = max(lo, energy - y - error), min(hi, energy - y + error)
    times = sorted(rows)
    hi = energy
    for t in times:
        hi = min(hi, rows[t][1])
        rows[t] = rows[t][0], hi
    lo = Q(0)
    for t in reversed(times):
        lo = max(lo, rows[t][0])
        hi = rows[t][1]
        if lo > hi or hi <= 0:
            raise ValueError(f"incompatible data at time {t}")
        rows[t] = lo, hi
    return [(t, *rows[t]) for t in times]


def outer(u, lower, r):
    """Lower bound u*(lower/u)**r for the target residual."""
    if lower <= u:
        return u * power(lower / u, r)[0]
    # Reversing time can put the ratio above 1. Its reciprocal stays in
    # [0,1] and has a strictly positive upper bound.
    return u / power(u / lower, r)[1]


def plane(z, q3_high, q4_low):
    """A lower bound for Q(6d) from Q(3d) and Q(4d), valid for every z in [0,1]."""
    den = 3 + 2*z + z*z
    fourth = 3*(1 + z + z*z)**2
    third = den - z**4*(1 + 2*z) - fourth
    # third is nonpositive and fourth is positive, even with noisy samples.
    return (third*q3_high + fourth*q4_low) / den


def support(q3_high, q4_low):
    # Search for a good supporting plane. The lower bound is valid even
    # when the best contact point is not on the rational search grid.
    lo, hi = 0, 100001
    while hi - lo > 1:
        mid = (lo + hi) // 2
        z = Q(mid, 100000)
        if q3_high*z**3 <= (q4_low - q3_high)*(1 + z + z*z):
            lo = mid
        else:
            hi = mid
    return Q(lo, 100000)


def predict(samples, target, energy=1):
    target, energy = number(target), number(energy)
    if target < 0 or energy <= 0:
        raise ValueError("need a nonnegative target and a positive energy ceiling")
    rows = residuals(samples, energy)
    low, high = Q(0), energy
    low_at, high_at = [], []
    for t, lo, hi in rows:
        if t >= target and lo > low:
            low, low_at = lo, [t]
        if t <= target and hi < high:
            high, high_at = hi, [t]
    for (a, la, ua), (b, lb, ub) in combinations(rows, 2):
        if target == a or target == b:
            continue
        if a < target < b:
            q = (target - a) / (b - a)
            bound = ua * power(ub / ua, q)[1]
            if bound < high:
                high, high_at = bound, [a, b]
        else:
            if b < target:
                bound = outer(ua, lb, (target - a) / (b - a))
            else:
                bound = outer(ub, la, (b - target) / (b - a))
            if bound > low:
                low, low_at = bound, [a, b]
    # An additional plane applies whenever the times are in ratio 3:4:6.
    contact = None
    remaining = {t: (lo, hi) for t, lo, hi in rows}
    a, b = target / 2, 2 * target / 3
    if target and a in remaining and b in remaining:
        q3_high, q4_low = energy - remaining[a][0], energy - remaining[b][1]
        z = support(q3_high, q4_low)
        bound = energy - plane(z, q3_high, q4_low)
        if bound < high:
            high, high_at, contact = bound, [a, b], z
    if low > high or high <= 0:
        raise ValueError("incompatible readings under the heat model")
    return {
        "lower": energy - high,
        "upper": energy - low,
        "midpoint": energy - (low + high) / 2,
        "radius": (high - low) / 2,
        "lower_times": high_at,
        "upper_times": low_at,
        "support": contact,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--target", required=True)
    parser.add_argument("--energy", default="1", help="energy ceiling (default 1)")
    parser.add_argument("--sample", nargs=3, action="append", type=str.strip, default=[],
                        metavar=("TIME", "HEAT", "ABS_ERROR"))
    # argparse treats -1/100 and -1e-2 as option names. Quote the
    # leading sign with a space, stripped before numeric validation.
    args = parser.parse_args([" " + arg if re.match(r"^-[.0-9]", arg) else arg
                              for arg in sys.argv[1:]])
    try:
        result = predict(args.sample, args.target, args.energy)
    except ValueError as exc:
        parser.error(str(exc))
    with localcontext() as ctx:
        ctx.prec = 12
        preview = {k: str(Decimal(x.numerator) / Decimal(x.denominator))
                   for k, x in result.items() if isinstance(x, Q)}
    print(json.dumps(dict(target=number(args.target), energy=number(args.energy),
                          **result, approximate=preview), default=str, indent=2))


if __name__ == "__main__":
    main()
