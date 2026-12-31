"""WP 49. Compute worst errors for pressure on a three-dimensional box.

Example: python3 drive_window.py 5/2 35/6 --mach 3 --box 11/32 1 0 1 0 1

The box uses (left, right] on all axes. All computations up to display
are rational. Lean proves the real bounds and the rational endpoint
checks. The Python program and its input and display code are separate.
"""
import argparse
from fractions import Fraction as Q
import json
from math import isqrt
import sys

if __package__:
    from . import drive
else:
    import drive


HALF = Q(1, 2)


def _window(k, d, eps):
    k, d, eps = map(drive._rational, (k, d, eps))
    if k < 0 or d <= HALF or eps <= 0:
        raise ValueError("expected k >= 0, d > 1/2 and tolerance > 0")
    return k, d, eps


def _cap(k, x):
    return 4*x/3 + 2*k*x*x/3


def validate(k, d, epsilon):
    """The run_spec window for one exact reading and coefficient."""
    k, d, eps = _window(k, d, epsilon)
    cap = _cap(k, 1+d)
    radius = min(eps, (d-HALF)/(4*cap))
    steps = max(1, (cap*d // radius).bit_length())
    c = sum(drive.bisect(k, d, steps)) / 2
    gain = _cap(k, c+radius)
    cert = {
        "center": c, "radius": radius, "steps": steps,
        "residual": abs(drive.response(k, c)-d),
        "contraction": 1-4*(c-radius)/(3*gain),
    }
    if not verify_window(k, d, eps, cert):
        raise ArithmeticError("the returned window failed its inequalities")
    return cert


def verify_window(k, d, epsilon, cert):
    """Verify the sufficient conditions directly, without re-solving for Q."""
    k, d, eps = _window(k, d, epsilon)
    if not isinstance(cert, dict) or set(cert) != {
            "steps", "center", "radius", "residual", "contraction"}:
        return False
    if type(cert["steps"]) is not int or cert["steps"] < 1:
        return False
    if any(type(cert[n]) is not Q for n in ("center", "radius", "residual", "contraction")):
        return False
    c, r = cert["center"], cert["radius"]
    if not (0 < r <= eps and 1 < c-r):
        return False
    cap = _cap(k, 1+d)
    low = 4*(c-r)/3
    return (r == min(eps, (d-HALF)/(4*cap))
            and cert["steps"] == max(1, (cap*d // r).bit_length())
            and cert["residual"] == abs(drive.response(k, c)-d) <= low*r
            and cert["contraction"] == 1-low/_cap(k, c+r) < 1)


def _geometry(box, order):
    if type(order) is not int:
        raise TypeError("order must be an integer")
    if order < 1:
        raise ValueError("order must be positive")
    box = tuple(map(drive._rational, box))
    if len(box) != 6 or any(lo > hi for lo, hi in zip(box[::2], box[1::2])):
        raise ValueError("provide ordered endpoints x0 x1 y0 y1 z0 z1")
    return box


def cost(box, order, s, p, q, h):
    """p-th power integral of the difference of two pressure steps.

    Positions s and q are independent. The upstream pressure is 1/2.
    """
    l, r, y0, y1, z0, z1 = _geometry(box, order)
    s, p, q, h = map(drive._rational, (s, p, q, h))
    return (y1-y0)*(z1-z0)*(
        abs(p-HALF)**order*max(0, min(r, q)-max(l, s))
        + abs(h-HALF)**order*max(0, min(r, s)-max(l, q))
        + abs(p-h)**order*max(0, r-max(l, s, q)))


def _distance(box, order, mach, time, x, y):
    return cost(box, order, (mach-x)*time, drive.pressure(x),
                (mach-y)*time, drive.pressure(y))


def root_interval(v, order, bits=64):
    """Enclose a nonnegative real root in dyadics to absolute error 2^-bits."""
    v = drive._rational(v)
    if type(order) is not int or type(bits) is not int:
        raise TypeError("integer order and precision required")
    if v < 0 or order < 1 or bits < 0:
        raise ValueError("expected a nonnegative value, positive order and nonnegative precision")
    if not v or order == 1:
        return (v, v)
    scale = 1 << bits
    n, rest = divmod(v.numerator << (bits*order), v.denominator)
    if order == 2:
        lo = isqrt(n)
    else:
        lo, hi = 0, 1 << ((n.bit_length()+order-1)//order)
        while hi - lo > 1:
            mid = (lo+hi)//2
            if mid**order <= n:
                lo = mid
            else:
                hi = mid
    high = lo if not rest and lo**order == n else lo + 1
    return Q(lo, scale), Q(high, scale)


def _bracket(k, d, n):
    if d <= HALF:
        return Q(1), Q(1)
    if not k:
        sq = (6*d+1)/4
        a, b = isqrt(sq.numerator), isqrt(sq.denominator)
        if a*a == sq.numerator and b*b == sq.denominator:
            return Q(a, b), Q(a, b)
    x, y = drive.bisect(k, d, n)
    return (x, x) if drive.response(k, x) == d else (x, y)


def _accept(k, d, p):
    return (type(p) is tuple and len(p) == 2 and all(type(x) is Q for x in p)
            and 1 <= p[0] <= p[1] and
            drive.response(k, p[0]) <= max(HALF, d) <= drive.response(k, p[1]))


def _estimate(distance, low, left, right, high, steps):
    # Evaluate the worst endpoints of the outer interval, but keep the
    # candidate strictly inside the inner interval to ensure feasibility.
    for _ in range(steps):
        trial = (left+right)/2
        a, b = distance(low, trial), distance(trial, high)
        if a == b:
            return trial
        if a < b:
            left = trial
        else:
            right = trial
    return (left+right)/2


def _cost_intervals(distance, order, low, left, right, high, z):
    free = distance(left, right)/2**order, distance(low, high)/2**order
    floor = max(free[0], min(distance(left, z), distance(z, right)))
    ceil = max(distance(low, z), distance(z, high))
    return free, (floor, ceil)

def _inputs(lower, upper, k_min, k_max, mach, time, box, order, steps, eps):
    l, u, a, b = drive._box(lower, upper, k_min, k_max)
    box = _geometry(box, order)
    drive._check_steps(steps)
    mach, time, eps = map(drive._rational, (mach, time, eps))
    if mach < 0 or time < 0 or eps <= 0:
        raise ValueError("mach and time must be nonnegative and tolerance positive")
    return l, u, a, b, mach, time, box, eps


def solve(lower, upper, k_min, k_max, mach, time, box, order, steps, epsilon=Q(1, 10**8)):
    """Bracket the optimal free and constrained pressure errors to power order.

    For a range, use both pairs of brackets as an independent certificate.
    For one exact solution, both optimal errors are zero. A separate
    calculation bounds the pressure error of the finite-precision trial.
    """
    l, u, a, b, mach, time, box, eps = _inputs(
        lower, upper, k_min, k_max, mach, time, box, order, steps, epsilon)

    def distance(x, y):
        return _distance(box, order, mach, time, x, y)

    if u <= HALF:
        return {"status": "empty"}
    if a == b and l == u:
        cert = validate(a, l, eps)
        c, r = cert["center"], cert["radius"]
        return {"status": "singleton", "window": cert,
                "free": (Q(0), Q(0)), "constrained": (Q(0), Q(0)),
                "trial_upper": max(distance(c-r, c), distance(c, c+r))}
    n = max(steps, drive._joint_steps(l, u, a, b, Q(1)))
    low, left = _bracket(b, l, n)
    right, high = _bracket(a, u, n)
    if left >= right:
        raise ArithmeticError("no separated inner bracket")
    z = _estimate(distance, low, left, right, high, steps)
    free, fit = _cost_intervals(distance, order, low, left, right, high, z)
    k = max(a, (l-drive.pressure(z))/drive.heat(z))
    return {"status": "range", "steps": n, "lower": (low, left), "upper": (right, high),
            "estimate": z, "coefficient": k, "reading": drive.response(k, z),
            "free": free, "constrained": fit}


def verify(lower, upper, k_min, k_max, mach, time, box, order, steps, epsilon, cert):
    """Check the claimed bounds for independent inputs. No search is repeated.

    The quality of a proposed strength is checked by its endpoint
    discrepancies. Several different proposals may have valid bounds.
    """
    l, u, a, b, mach, time, box, eps = _inputs(
        lower, upper, k_min, k_max, mach, time, box, order, steps, epsilon)

    def distance(x, y):
        return _distance(box, order, mach, time, x, y)

    if not isinstance(cert, dict):
        return False
    if u <= HALF:
        return cert == {"status": "empty"}
    for name in ("free", "constrained"):
        v = cert.get(name)
        if type(v) is not tuple or len(v) != 2 or any(type(q) is not Q for q in v):
            return False
    if l == u and a == b:
        if (set(cert) != {"status", "window", "free", "constrained", "trial_upper"}
                or cert["status"] != "singleton" or type(cert["trial_upper"]) is not Q
                or not verify_window(a, l, eps, cert["window"])):
            return False
        c, r = cert["window"]["center"], cert["window"]["radius"]
        return (cert["free"] == cert["constrained"] == (0, 0)
                and cert["trial_upper"] == max(distance(c-r, c), distance(c, c+r)))
    if (set(cert) != {"status", "steps", "lower", "upper", "estimate",
                      "coefficient", "reading", "free", "constrained"}
            or cert["status"] != "range" or type(cert["steps"]) is not int
            or cert["steps"] != max(steps, drive._joint_steps(l, u, a, b, Q(1)))
            or not _accept(b, l, cert["lower"]) or not _accept(a, u, cert["upper"])):
        return False
    low, left = cert["lower"]
    right, high = cert["upper"]
    z, k, d = cert["estimate"], cert["coefficient"], cert["reading"]
    if any(type(q) is not Q for q in (z, k, d)):
        return False
    if not (1 < z and left < z < right and a <= k <= b and l <= d <= u
            and drive.response(k, z) == d):
        return False
    scale = 1 << cert["steps"]
    if ((left-low)*scale > (l if l > HALF else 0) or (high-right)*scale > u):
        return False
    free, fit = _cost_intervals(distance, order, low, left, right, high, z)
    return cert["free"] == free and cert["constrained"] == fit


def _display_cost(order, bounds):
    low, high = bounds
    roots = root_interval(low, order)[0], root_interval(high, order)[1]
    return drive._interval(bounds) + "   norm " + drive._interval(roots)


def report(result, order):
    if result["status"] == "empty":
        return "No compressive shock. The largest reading is at or below 1/2."
    lines = [f"WP 49   pressure error   integral of |error|^{order} and L^{order} norm"]
    if result["status"] == "singleton":
        w = result["window"]
        lines.extend((
            "One strength. Both exact optimal errors are zero.",
            f"Certified in {w['steps']} bisections. Exact rational trial Q = {drive._exact(w['center'])}",
            f"Mach radius <= {drive._outward(w['radius'], True)}",
            f"Trial pressure error interval   {_display_cost(order, (Q(0), result['trial_upper']))}",
        ))
    else:
        lines.extend((
            f"Endpoint bisection budget   {result['steps']}",
            "Free estimate uses the mean of the two outer profiles at Q = "
            + drive._exact(result["lower"][0]) + " and " + drive._exact(result["upper"][1]),
            f"Feasible estimate Q = {drive._exact(result['estimate'])}",
            f"  witness k = {drive._exact(result['coefficient'])}   d = {drive._exact(result['reading'])}",
            "Optimal worst errors, including finite calculation uncertainty",
            "  Free              " + _display_cost(order, result["free"]),
            "  Single solution   " + _display_cost(order, result["constrained"]),
            "Upper limits apply to these estimates. Use --json for exact rational bounds.",
        ))
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("lower")
    parser.add_argument("upper")
    parser.add_argument("--k", nargs=2, default=("0", "0"), metavar=("MIN", "MAX"))
    parser.add_argument("--mach", default="0")
    parser.add_argument("--time", default="1")
    parser.add_argument("--box", nargs=6, required=True,
                        metavar=("X0", "X1", "Y0", "Y1", "Z0", "Z1"))
    parser.add_argument("--order", default=2, type=int, help="positive integer p for L^p")
    parser.add_argument("--steps", default=32, type=int, help="bisection steps for a range")
    parser.add_argument("--epsilon", default="1/100000000",
                        help="strength tolerance for a single reading and coefficient")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args([" " + s if len(s) > 1 and s[0] == "-" and s[1] in "0123456789."
                              else s for s in sys.argv[1:]])
    try:
        inputs = (*map(Q, (args.lower, args.upper, *args.k, args.mach, args.time)),
                  tuple(map(Q, args.box)), args.order, args.steps, Q(args.epsilon))
        result = solve(*inputs)
        if not verify(*inputs, result):
            raise ArithmeticError("pressure certificate did not verify")
        print(json.dumps(result, default=drive._exact, indent=2) if args.json
              else report(result, args.order))
    except (ValueError, ZeroDivisionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
