"""Evaluate WP 21, Sections 5–8, using rational arithmetic.

The input d denotes exp(-t). Results apply to the moving shock family
only. Optional discrete increments are supplied by the caller. The
program does not certify that a given computation is a CompareFV.Trial.
"""
import argparse
import sys
from fractions import Fraction as Q


def rational(value):
    if isinstance(value, float):
        raise ValueError("use integers, fractions or decimal strings")
    try:
        return Q(value)
    except ZeroDivisionError as exc:
        raise ValueError("zero denominator") from exc


def time_bounds(d, end):
    """Enclose -log(d) from below and above, checking the time window."""
    d, end = rational(d), rational(end)
    if not 0 < d <= 1:
        raise ValueError("expected 0 < d <= 1")
    if d == 1:
        return Q(0), Q(0)
    x = 1-d
    lower, power = Q(0), Q(1)
    for n in range(1, 129):
        power *= x
        lower += power/n
        if lower > end:
            raise ValueError("time exceeds the proven window")
        # Bound the tail of sum x^k/k by a geometric series.
        upper = lower + power*x/((n+1)*d)
        if upper <= end and upper-lower <= Q(1, 10**16):
            return lower, upper
    raise ValueError("unable to certify the time window at this precision")


def estimate(d, eps, y):
    """Return a midpoint, conditional radius and uniform minimax radius."""
    d, eps, y = map(rational, (d, eps, y))
    if not (0 < d <= 1 and eps >= 0):
        raise ValueError("expected 0 < d <= 1 and nonnegative noise")
    lo, hi = d/(1+(1-d)**2), d
    a, b = max(lo, y-eps), min(hi, y+eps)
    if a > b:
        raise ValueError("reading incompatible with the solution family")
    return 1-(a*a+b*b)/2, (b*b-a*a)/2, (hi*hi-max(lo, hi-2*eps)**2)/2


def budget(mach, normal, d, width=Q(1), reading=None, noise=None, increments=None):
    """Inputs are exact fractions. Width and increments use unit transverse area."""
    mach, normal, d, width = map(rational, (mach, normal, d, width))
    if mach < 0 or normal <= 1 or width <= 0:
        raise ValueError("expected M >= 0, N > 1 and positive width")
    if (reading is None) != (noise is None):
        raise ValueError("supply both half-slip reading and noise bound")
    b = (normal**2+2)/(3*normal)
    A = (1+2*normal*(normal-b))*b/(2*normal)
    t0, t1 = time_bounds(d, 1/(8*(A+2)))
    shock_rate = 2*normal*(A-normal/(2*b))
    lo = d/(1+(1-d)**2)
    if reading is None:
        mid = 1-(d*d+lo*lo)/2
        local = risk = (d*d-lo*lo)/2
    else:
        mid, local, risk = estimate(d, noise, reading)
    f0, f1 = width*(mid-local), width*(mid+local)
    result = {
        "front_speed": mach-normal,
        "vorticity_gain": normal/b,
        "time": (t0, t1),
        "shock_rate": shock_rate,
        "shock": (shock_rate*t0, shock_rate*t1),
        "friction": (f0, f1),
        "friction_estimate": width*mid,
        "conditional_radius": width*local,
        "uniform_radius": width*risk,
    }
    if increments is not None:
        semi, converged, stopped = map(rational, increments)
        result.update({
            "space": (semi-f1, semi-f0),
            "time_error": converged-semi,
            "iteration": stopped-converged,
            # Friction and space must use opposite endpoints.
            "net": (stopped+shock_rate*t0, stopped+shock_rate*t1),
        })
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mach", type=rational, required=True, help="laboratory Mach at the upstream origin")
    parser.add_argument("--normal", type=rational, required=True, help="upstream Mach relative to the shock")
    parser.add_argument("--d", type=rational, required=True, help="exp(-t), e.g. 26/27")
    parser.add_argument("--width", type=rational, default=Q(1), help="normal interval length")
    parser.add_argument("--reading", type=rational, help="signed half of the tangential difference")
    parser.add_argument("--noise", type=rational, help="absolute error bound on the half difference")
    parser.add_argument("--increments", type=rational, nargs=3, metavar=("SEMI", "CONVERGED", "STOPPED"),
                        help="optional internal energy increments per unit transverse area")
    # Older argparse treats a negative fraction such as -1/3 as an
    # option. Fraction accepts leading whitespace on numeric tokens.
    tokens = [" "+s if s.startswith("-") and s[1:2].isdigit() else s
              for s in sys.argv[1:]]
    args = parser.parse_args(tokens)
    try:
        values = budget(**vars(args))
    except ValueError as exc:
        parser.error(str(exc))
    print("WP 21 moving shock family, nondimensional, unit transverse area")
    for key, value in values.items():
        label = f"{key:<20}"
        if isinstance(value, tuple):
            print(f"{label} [{value[0]}, {value[1]}]")
        else:
            print(f"{label} {value}")


if __name__ == "__main__":
    main()
