"""WP 48. Recover one particle's thermal history at zero regularization.

The two inputs bound the dimensionless total entropy density increment at
time T, relative to the no-transfer value on the same side of the shock.
Keep the mechanical fields and material label fixed. Each requested time
is between zero and T. The four bands are marginal intervals. Their
midpoints need not form a single solution. The separate trajectory uses
one feasible terminal midpoint throughout the time interval.

This rational evaluator assumes a certified interval at this label.
It implements the scalar inverse and backward map. It does not turn
almost-everywhere spatial data into a point measurement. The Python
code is outside the Lean proof.
"""
import argparse
from decimal import Decimal, MAX_EMAX, MIN_EMIN, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction as Q
import json
from math import isqrt, prod
import sys


def _rational(x):
    if type(x) not in (int, Q):
        raise TypeError("use integers or Fractions")
    return Q(x)


def _sqrt(x, bits):
    """Enclose sqrt(x) on a dyadic grid, returning rational roots exactly."""
    n, d = x.numerator, x.denominator
    a, b = isqrt(n), isqrt(d)
    if a*a == n and b*b == d:
        return Q(a, b), Q(a, b)
    k = isqrt((n << (2*bits)) // d)
    return Q(k, 1 << bits), Q(k+1, 1 << bits)


def _exp_product(h, cost, bits):
    """Bound cost * (exp(h) - 1) from positive terms for 0 < h <= 1."""
    term = partial = cost*h
    n = 1
    while True:
        term *= h/(n+1)
        # Every ratio after this omitted term is at most h/(n+2).
        tail = term/(1 - h/(n+2))
        if tail <= Q(1, 1 << bits):
            return partial, partial + tail
        partial += term
        n += 1


def _endpoint(h, cost, limit, bits):
    """Intersect one reading with the physical range, then invert it.

    The flag certifies h <= the maximum reading, h above it, or a
    comparison still unresolved at this precision. A value above the
    maximum clips to limit only for use as an upper endpoint.
    """
    if h <= 0:
        return (Q(0), Q(0)), True
    edge = limit*(1-limit)
    if cost*h >= edge:  # exp(h) - 1 > h, including when limit is zero
        return (limit, limit), False
    lo, hi = _exp_product(h, cost, bits)
    if lo >= edge:  # The lower sum omits a strictly positive tail.
        return (limit, limit), False
    # For m <= limit <= 1/16, the inverse of m*(1-m) has slope <= 8/7.
    low = (1 - _sqrt(1-4*lo, bits)[1])/2
    high = limit if hi >= edge else min(limit, (1 - _sqrt(1-4*hi, bits)[0])/2)
    return (low, high), True if hi <= edge else None


def _band(p, q, singleton):
    """p, q enclose the lower and upper endpoints of one true interval."""
    width = (Q(0), Q(0)) if singleton else (max(Q(0), q[0]-p[1]), q[1]-p[0])
    return {
        "lower": p, "upper": q,
        "width": width,
        "midpoint": ((p[0]+q[0])/2, (p[1]+q[1])/2),
        "cover_center": (p[0]+q[1])/2,
        "cover_radius": (q[1]-p[0])/2,
    }


def _roots(pair, limit, bits):
    """Square-root bracket clipped to the known terminal clock range."""
    return _sqrt(pair[0], bits)[0], min(limit, _sqrt(pair[1], bits)[1])


def _bands(t, beta, shear, terminal_clock, lower, upper, roots, singleton):
    clock = beta*t*t/(1+t*t)
    speed = 2*beta*t/(1+t*t)**2
    gap = terminal_clock-clock
    base = 1+shear*shear*t

    def trace(pair, root):
        # Backward map on square roots, clipped to [0, clock]. Clipping
        # keeps the exact initial value even at low numerical precision.
        a = max(Q(0), root[0]-gap)
        b = max(Q(0), root[1]-gap)
        w = pair if gap == 0 else (a*a, b*b)
        return w, (2*speed*a, 2*speed*b)

    m, j = trace(lower, roots[0])
    n, k = trace(upper, roots[1])
    return {
        "transfer": _band(m, n, singleton),
        "power": _band(j, k, singleton),
        "cold": _band((base+m[0], base+m[1]), (base+n[0], base+n[1]), singleton),
        "hot": _band((base+1-n[1], base+1-n[0]), (base+1-m[1], base+1-m[0]), singleton),
    }


def solve(lower, upper, *, time=1, at=None, shear=1, label=(0, 0, 0),
          bits=40, mach=0, relative=2):
    """Return rational outer bounds for delta = 0 at fixed material label.

    All physical inputs must be integers or Fractions. bits >= 0 controls
    absolute error in each *endpoint*, independently of observation noise.
    For undetermined status all intervals are conditional on feasibility.
    A nonempty reading gives an interval of terminal transfers. Every
    single-time extremum comes from one of its two endpoints.
    The trajectory field encloses the single path formed by propagating
    the midpoint of the true feasible terminal interval back to all t.
    uniform bounds the difference between any two such histories at any
    common time in [0,T], including times omitted from the sample list.

    With n = bits+3, the endpoint bracket for terminal transfer has
    width <= (8/7+1) * 2^(-2n), including both square-root roundings.
    Taking its square root widens this to at most 4 * 2^(-n) including
    rounding. The backward shift and clipping preserve this bound. Both
    squaring on [0, 1/4] and multiplying by twice the clock speed have
    gain <= 1/2. Thus even the width bracket is within 2^(-bits).
    """
    lower, upper, time, shear, mach, relative = map(
        _rational, (lower, upper, time, shear, mach, relative))
    label = tuple(map(_rational, label))
    at = tuple(map(_rational, at)) if at is not None else (time,)
    if type(bits) is not int or bits < 0:
        raise ValueError("bits must be a nonnegative integer")
    if lower > upper:
        raise ValueError("lower reading exceeds upper reading")
    if len(label) != 3:
        raise ValueError("expected three material coordinates")
    if time <= 0 or not at or any(t < 0 or t > time for t in at):
        raise ValueError("require T > 0 and sample times in [0,T]")
    if shear < 0 or mach < 0 or relative <= 1:
        raise ValueError("require shear >= 0, laboratory Mach >= 0 and relative Mach > 1")

    beta = prod(((1-y*y)/(1+y*y))**2 for y in label)/4
    terminal_clock = beta*time*time/(1+time*time)
    limit = terminal_clock**2
    base = 1+shear*shear*time
    cost = base*(base+1)
    result = {
        "reading": (lower, upper), "time": time, "shear": shear, "label": label,
        "mach": mach, "relative": relative, "bits": bits, "beta": beta,
        "transfer_limit": limit, "status": "empty", "terminal": None,
        "uniform": None, "samples": [],
    }
    if upper < 0:
        return result
    p, ok = _endpoint(lower, cost, limit, 2*(bits+3))
    if ok is False:
        return result
    q = p if lower == upper else _endpoint(upper, cost, limit, 2*(bits+3))[0]
    singleton = lower == upper or limit == 0 or upper == 0
    result["status"] = "feasible" if ok else "undetermined"
    result["terminal"] = _band(p, q, singleton)
    roots = _roots(p, terminal_clock, bits+3), _roots(q, terminal_clock, bits+3)
    center = result["terminal"]["midpoint"]
    center_root = _roots(center, terminal_clock, bits+3)
    # The backward map is nonexpansive on transfers and on their square
    # roots. The clock speed 2 beta t/(1+t^2)^2 peaks at t = 1/sqrt(3).
    peak = beta * min(2*time, 3*_sqrt(Q(3), bits+3)[1]/8)
    spread = Q(0) if singleton else roots[1][1] - roots[0][0]
    result["uniform"] = {
        "transfer_and_temperatures": result["terminal"]["width"][1],
        "power": 2*peak*spread,
    }
    y1, y2, y3 = label
    for t in at:
        x1 = y1-relative+(mach+shear*y2)*t
        front = (mach-relative)*t
        chosen = _bands(t, beta, shear, terminal_clock, center, center,
                        (center_root, center_root), True)
        result["samples"].append({
            "time": t, "position": (x1, y2, y3), "front": front,
            "side": "upstream" if x1 < front else "downstream" if x1 > front else "front",
            "bands": _bands(t, beta, shear, terminal_clock, p, q, roots, singleton),
            "trajectory": {name: band["lower"] for name, band in chosen.items()},
        })
    return result


def _exact(x):
    # Decimal(int) is exact even for denominators beyond the default
    # interpreter limit on decimal string conversions of long integers.
    n = str(Decimal(x.numerator))
    return n if x.denominator == 1 else n + "/" + str(Decimal(x.denominator))


def _outward(x, up, digits):
    with localcontext() as ctx:
        # Reserve integer places separately. The output precision must also
        # resolve a small transfer on top of a very large background energy.
        exponent = max(0, x.numerator.bit_length()-x.denominator.bit_length()+1)
        ctx.prec = digits + (exponent*30103+99999)//100000
        ctx.Emax, ctx.Emin = MAX_EMAX, MIN_EMIN
        ctx.rounding = ROUND_CEILING if up else ROUND_FLOOR
        return str(Decimal(x.numerator)/Decimal(x.denominator))


def report(result):
    """Round displayed intervals outwards. JSON preserves all exact bounds."""
    def span(pair):
        digits = max(12, (result["bits"]*30103)//100000 + 3)
        lo = _outward(pair[0], False, digits)
        hi = _outward(pair[1], True, digits)
        return lo if lo == hi else f"[{lo}, {hi}]"

    lines = [
        f"WP 48   delta = 0   T = {_exact(result['time'])}   status = {result['status']}",
        f"Entropy increment   {span(result['reading'])}",
    ]
    if result["status"] == "empty":
        return "\n".join(lines + ["No admissible history matches this interval."])
    if result["status"] == "undetermined":
        lines.append("Feasibility unresolved. Bounds assume a solution exists. Increase --bits.")
    terminal = result["terminal"]
    lines.append("Terminal transfer   " + span((terminal["lower"][0], terminal["upper"][1])))
    lines.append("Pairwise differences at any common time in [0,T]")
    for name, bound in result["uniform"].items():
        lines.append(f"  {name.replace('_', ' ')} <= {_outward(bound, True, 12)}")
    lines.append("Each range includes numerical error. Width measures only the variation among "
                 "admissible histories.")
    lines.append("Midpoints are local to each time. Trajectory uses the same terminal "
                 "midpoint at every time.")
    lines.append("Use --json for exact rational bounds and cover radii.")
    for sample in result["samples"]:
        x = ", ".join(map(_exact, sample["position"]))
        lines.append(f"\nt = {_exact(sample['time'])}   x = ({x})   "
                     f"front = {_exact(sample['front'])}   {sample['side']}")
        for name, band in sample["bands"].items():
            extent = span((band["lower"][0], band["upper"][1]))
            lines.append(f"  {name:9} {extent}   midpoint {span(band['midpoint'])}"
                         f"   width {span(band['width'])}"
                         f"   trajectory {span(sample['trajectory'][name])}")
    return "\n".join(lines)


def main():
    p = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    p.add_argument("lower", help="lower entropy increment")
    p.add_argument("upper", help="upper entropy increment")
    p.add_argument("--time", metavar="T", default="1", help="positive final time (default 1)")
    p.add_argument("--at", nargs="+", metavar="t", help="sample times in [0,T] (default T)")
    p.add_argument("--shear", default="1", help="nonnegative shear (default 1)")
    p.add_argument("--label", nargs=3, metavar=("Y1", "Y2", "Y3"), default=("0",)*3,
                   help="material label (default 0 0 0)")
    p.add_argument("--bits", type=int, default=40, help="absolute endpoint accuracy in bits")
    p.add_argument("--mach", default="0", help="laboratory Mach number (default 0)")
    p.add_argument("--relative", default="2", help="relative Mach number > 1 (default 2)")
    p.add_argument("--json", action="store_true", help="include exact fractions as strings")
    # Argparse otherwise interprets signed fractions and exponents as options.
    args = p.parse_args([" "+s if len(s)>1 and s[0] == "-" and s[1] in "0123456789."
                         else s for s in sys.argv[1:]])
    try:
        result = solve(Q(args.lower), Q(args.upper), time=Q(args.time),
                       at=map(Q, args.at) if args.at else None, shear=Q(args.shear),
                       label=map(Q, args.label), bits=args.bits,
                       mach=Q(args.mach), relative=Q(args.relative))
        print(json.dumps(result, default=_exact, indent=2) if args.json else report(result))
    except (ValueError, ZeroDivisionError) as exc:
        p.error(str(exc))


if __name__ == "__main__":
    main()
