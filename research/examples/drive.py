"""WP 49. Enclose compressive shock strengths from an uncertain pressure/heat reading.

Inputs are dimensionless. d = pressure(Q) + k * heat(Q), with independent
intervals for d and k. Q > 1 is the normal Mach number relative to the wave.
The laboratory Mach number M gives the speed M - Q and position t * (M - Q).

With --joint EPS, also find a single feasible shock that simultaneously
estimates Q and heat. Normalize each error by the full range of its output.
EPS controls numerical precision, not the uncertainty of the measurements.

The rational computations mirror drive.lean, drive_joint.lean and
drive_cert.lean. The Python evaluator and display are outside the proof.
"""
import argparse
from fractions import Fraction as Q
import json
import sys


THRESHOLD = Q(1, 2)
LABELS = {
    "relative_mach": "Relative Mach Q",
    "heat": "Shock heating",
    "speed": "Speed M-Q",
    "position": "Position t(M-Q)",
}


def _rational(value):
    if type(value) is Q:
        return value
    if type(value) is int:
        return Q(value)
    raise TypeError("use integers or Fractions")


def _strength(x):
    x = _rational(x)
    if x < 1:
        raise ValueError("relative Mach number must be at least 1")
    return x


def pressure(x):
    """Downstream pressure, including the sonic limit at x = 1."""
    x = _strength(x)
    return (4*x*x - 1) / 6


def heat(x):
    """Irreversible shock heating, including the sonic limit at x = 1."""
    x = _strength(x)
    return 2*(x*x - 1)**3 / (9*x*(x*x + 2))


def response(k, x):
    k = _rational(k)
    if k < 0:
        raise ValueError("coefficient must be nonnegative")
    return pressure(x) + k*heat(x)


def _check_steps(n):
    if type(n) is not int:
        raise TypeError("steps must be an integer")
    if n < 0:
        raise ValueError("steps must be nonnegative")


def bisect(k, d, n):
    """Bracket recover(k,d) in exactly n halvings using Lean's tie convention.

    For d <= 1/2 the returned (1, 1) brackets the sonic *limit* only.
    Neither this value nor any smaller Q represents a compressive shock.
    """
    k, d = map(_rational, (k, d))
    _check_steps(n)
    if k < 0:
        raise ValueError("coefficient must be nonnegative")
    if d <= THRESHOLD:
        return Q(1), Q(1)
    left, right = Q(1), 1 + d
    for _ in range(n):
        middle = (left + right) / 2
        if response(k, middle) <= d:
            left = middle
        else:
            right = middle
    return left, right


def _band(p, q, lower_attained, upper_attained, singleton):
    """Apply band_spec to brackets p and q of the infimum and supremum."""
    outside = (q[1] - p[0]) / 2
    inside = max(Q(0), (q[0] - p[1]) / 2)
    return {
        "lower": p, "upper": q,
        "lower_attained": lower_attained, "upper_attained": upper_attained,
        "cover_center": (p[0] + q[1]) / 2,
        "cover_radius": outside,
        # Even an irrational singleton has exact optimal radius zero.
        # Its numerical cover still has the finite bisection uncertainty.
        "radius": (Q(0), Q(0)) if singleton else (inside, outside),
    }


def _signs(lower, upper, k_min, k_max, mach):
    """Use the exact feasibility inequalities at Q=M, even for wide brackets."""
    if mach <= 1:
        return ("negative",)
    left, right = response(k_min, mach), response(k_max, mach)
    signs = []
    if left < upper:  # Some Q exceeds M.
        signs.append("negative")
    if left <= upper and lower <= right:
        signs.append("zero")
    if lower < right:
        signs.append("positive")
    return tuple(signs)


def _box(lower, upper, k_min, k_max):
    l, u, a, b = map(_rational, (lower, upper, k_min, k_max))
    if l > u:
        raise ValueError("reading endpoints must be ordered")
    if not 0 <= a <= b:
        raise ValueError("coefficient endpoints must satisfy 0 <= k_min <= k_max")
    return l, u, a, b


def _joint_steps(l, u, a, b, eps):
    """jointSteps for positive tolerance and a nonempty, nonsingleton range."""
    # The lower bound gap on the true Mach width stays positive even if
    # the only uncertainty is in the coefficient. See gap_spec.
    top = 1 + u
    heat_slope = 2*top**2/3
    near = 1 + (u - THRESHOLD)/(4*top/3 + a*heat_slope)
    gap = (u - max(l, THRESHOLD) + (b-a)*heat(near))/(4*top/3 + b*heat_slope)
    span = (l if l > THRESHOLD else 0) + u
    rate_cost = 3*span/gap + Q(1, 4)
    mach_cost = 4*span + u/4
    cost = max(rate_cost, mach_cost, heat_slope*mach_cost)
    # Lean's Nat.log2(0) is zero. Never round the ratio to a float.
    return max(1, (cost // min(1, eps)).bit_length())


def _rate_bisect(p, q, n):
    """Bracket the crossing for the inner interval [p, q]."""
    fp, fq = heat(p), heat(q)
    lo, hi = Q(1, 2), Q(3, 4)
    for _ in range(n):
        mid = (lo+hi)/2
        if heat(p + mid*(q-p)) - fq + mid*(fq-fp) <= 0:
            lo = mid
        else:
            hi = mid
    return lo, hi


def solve_joint(lower, upper, k_min, k_max, tolerance):
    """Mirror solveJoint with a feasible witness and intermediate brackets.

    The witness's worst normalized error is at most rate[1], and every
    feasible estimate incurs at least rate[0]. The rate, optimal Mach and
    optimal heat intervals each have width strictly below tolerance.
    Return None if there is no shock or the true widths are zero.
    """
    l, u, a, b = _box(lower, upper, k_min, k_max)
    eps = _rational(tolerance)
    if eps <= 0:
        raise ValueError("joint tolerance must be positive")
    if u <= THRESHOLD or (l == u and a == b):
        return None
    n = _joint_steps(l, u, a, b, eps)
    low, p = bisect(b, l, n)
    q, high = bisect(a, u, n)
    if p >= q:
        raise ArithmeticError("joint endpoint brackets did not separate")
    left, right = _rate_bisect(p, q, n)
    retained = min((q-p)/(high-low), (heat(q)-heat(p))/(heat(high)-heat(low)))
    t, s = left*retained, 1-(1-right)*retained
    optimal = low+t*(q-low), p+s*(high-p)
    y = p+right*(q-p)
    k = max(a, (l-pressure(y))/heat(y))
    cert = {
        "steps": n, "tolerance": eps, "lower": (low, p), "upper": (q, high),
        "inner_rate": (left, right), "rate": (t, s), "optimal": optimal,
        "optimal_heat": tuple(map(heat, optimal)),
        "estimate": y, "heat": heat(y), "coefficient": k, "reading": response(k, y),
    }
    if not verify_joint(l, u, a, b, eps, cert):
        raise ArithmeticError("joint certificate failed verification")
    return cert


def _bracket(k, d, low, high, scale):
    if d <= THRESHOLD:
        return low == high == 1
    # Monotonicity and grid alignment suffice. No bisection replay.
    return (1 <= low < high <= 1+d and (high-low)*scale == d
            and (low-1) % (high-low) == 0 and response(k, low) <= d < response(k, high))


def verify_joint(lower, upper, k_min, k_max, tolerance, cert):
    """Check a solve_joint result in memory against independent inputs.

    Use rational sign tests, grid checks and worst endpoints, without
    re-running either bisection. Reject floats, even exactly representable
    ones. As for solve_joint, invalid input parameters raise an exception.
    """
    l, u, a, b = _box(lower, upper, k_min, k_max)
    eps = _rational(tolerance)
    if eps <= 0:
        raise ValueError("joint tolerance must be positive")
    if u <= THRESHOLD or (l == u and a == b):
        return cert is None
    if not isinstance(cert, dict) or type(cert.get("steps")) is not int:
        return False
    for key in ("tolerance", "estimate", "heat", "coefficient", "reading"):
        if type(cert.get(key)) is not Q:
            return False
    for key in ("lower", "upper", "inner_rate", "rate", "optimal", "optimal_heat"):
        pair = cert.get(key)
        if type(pair) is not tuple or len(pair) != 2 or any(type(x) is not Q for x in pair):
            return False
    n = cert["steps"]
    if cert["tolerance"] != eps or n != _joint_steps(l, u, a, b, eps):
        return False
    scale = 1 << n
    low, p = cert["lower"]
    q, high = cert["upper"]
    if not (p < q and _bracket(b, l, low, p, scale) and _bracket(a, u, q, high, scale)):
        return False
    left, right = cert["inner_rate"]
    if not (Q(1, 2) <= left < right <= Q(3, 4) and 4*scale*(right-left) == 1
            and (4*scale*left).denominator == 1):
        return False
    fp, fq = heat(p), heat(q)
    y, fy = cert["estimate"], cert["heat"]
    k, d = cert["coefficient"], cert["reading"]
    if not (y == (1-right)*p + right*q and p < y < q and fy == heat(y)
            and heat((1-left)*p + left*q) <= (1-left)*fq + left*fp
            and (1-right)*fq + right*fp < fy
            and a <= k <= b and l <= d <= u and response(k, y) == d == max(l, response(a, y))):
        return False
    t, s = cert["rate"]
    if not 0 < t < s < 1:
        return False
    # At least one coordinate limits retention. Check both scale changes
    # by cross products, then check all possible endpoint errors directly.
    tight = False
    for A, P, Y, R, B in ((low, p, y, q, high), (heat(low), fp, fy, fq, heat(high))):
        if not (t*(B-A) <= left*(R-P) and (1-s)*(B-A) <= (1-right)*(R-P)
                and Y-A <= s*(R-A) and B-Y <= s*(B-P)):
            return False
        tight |= t*(B-A) == left*(R-P) and (1-s)*(B-A) == (1-right)*(R-P)
    x, z = cert["optimal"]
    return (tight and x == (1-t)*low + t*q and z == (1-s)*p + s*high and x <= y <= z
            and cert["optimal_heat"] == (heat(x), heat(z))
            and all(cert[key][1]-cert[key][0] < eps for key in ("rate", "optimal", "optimal_heat")))


def solve(lower, upper, k_min, k_max, mach, time, steps, *, joint=None):
    """Enclose four marginal ranges for all admissible shocks.

    Supply int or Fraction values and a nonnegative integer step count.
    For feasible input, each band has two rational pairs, lower and upper,
    enclosing the true endpoints. Attainment flags refer to these endpoints.
    The pair radius bounds the optimal unconstrained scalar worst-case error.
    The rational estimate cover_center is guaranteed with cover_radius.
    Different marginal estimates need not belong to a common shock. Pass a
    positive joint tolerance to additionally request a shared estimate.
    """
    lower, upper, k_min, k_max = _box(lower, upper, k_min, k_max)
    mach, time = map(_rational, (mach, time))
    _check_steps(steps)
    if mach < 0 or time < 0:
        raise ValueError("laboratory Mach number and time must be nonnegative")

    feasible = upper > THRESHOLD
    singleton = feasible and lower == upper and k_min == k_max
    result = {
        "reading": (lower, upper), "coefficient": (k_min, k_max),
        "mach": mach, "time": time, "steps": steps,
        "feasible": feasible, "singleton": singleton, "speed_signs": (), "bands": {},
    }
    if joint is not None:
        result["joint"] = solve_joint(lower, upper, k_min, k_max, joint)
    if not feasible:
        return result

    # Increasing in both arguments, the response inverts at opposite corners.
    p = bisect(k_max, lower, steps)
    q = p if singleton else bisect(k_min, upper, steps)
    closed = lower > THRESHOLD
    slow = (mach - q[1], mach - q[0])
    fast = (mach - p[1], mach - p[0])
    result["speed_signs"] = _signs(lower, upper, k_min, k_max, mach)
    result["bands"] = {
        "relative_mach": _band(p, q, closed, True, singleton),
        "heat": _band(tuple(map(heat, p)), tuple(map(heat, q)), closed, True, singleton),
        "speed": _band(slow, fast, True, closed, singleton),
        "position": _band(tuple(time*v for v in slow), tuple(time*v for v in fast),
                          True, closed or time == 0, singleton or time == 0),
    }
    return result


def _integer_text(n):
    """Format long computed integers without changing interpreter limits."""
    try:
        return str(n)
    except ValueError:
        # Even modest sonic inputs can give optimal heat denominators
        # longer than Python's default decimal conversion limit.
        value, blocks = abs(n), []
        while value >= 10**512:
            value, tail = divmod(value, 10**512)
            blocks.append(f"{tail:0512d}")
        return ("-" if n < 0 else "") + str(value) + "".join(reversed(blocks))


def _exact(value):
    top = _integer_text(value.numerator)
    return top if value.denominator == 1 else top + "/" + _integer_text(value.denominator)


def _exponent(value):
    """Decimal exponent of a positive rational, including powers of ten."""
    n, d = value.numerator, value.denominator
    return len(_integer_text(n//d))-1 if n >= d else -len(_integer_text((d-1)//n))


def _outward(value, up, digits=12):
    """Round a rational to significant digits by directed integer division."""
    if not value:
        return "0"
    exponent = _exponent(abs(value))
    scaled = value * Q(10)**(digits - 1 - exponent)
    units = -(-scaled // 1) if up else scaled // 1
    sign = "-" if units < 0 else ""
    parts = _integer_text(abs(units))
    if len(parts) > digits:
        parts, exponent = parts[:-1], exponent + 1
    if -4 <= exponent < digits:
        if exponent < 0:
            s = "0." + "0"*(-1 - exponent) + parts
        else:
            s = parts[:exponent+1] + "." + parts[exponent+1:]
        return sign + s.rstrip("0").rstrip(".")
    s = (parts[0] + "." + parts[1:]).rstrip("0").rstrip(".")
    return f"{sign}{s}e{exponent}"


def _interval(pair, tolerance=None):
    digits = 12
    magnitude = max(map(abs, pair))
    if tolerance is not None and magnitude:
        # Spend at most a tenth of the slack on rounding each endpoint.
        room = tolerance - (pair[1]-pair[0])
        digits = max(digits, _exponent(magnitude) - _exponent(room) + 2)
    lo, hi = _outward(pair[0], False, digits), _outward(pair[1], True, digits)
    return lo if lo == hi else f"[{lo}, {hi}]"


def _joint_report(cert):
    if cert is None:
        return ["\nNo joint rate. Both true ranges have zero width."]
    eps = cert["tolerance"]
    lines = [f"\nJoint estimate    tolerance = {_exact(eps)}    joint steps = {cert['steps']}",
             "Errors in Q and heat are divided by their respective full ranges.",
             "The witness covers both at the upper rate. No fit beats the lower rate.",
             f"  minimum rate    {_interval(cert['rate'], eps)}",
             f"  optimal Q       {_interval(cert['optimal'], eps)}",
             f"  optimal heat    {_interval(cert['optimal_heat'], eps)}",
             "Each bracket is narrower than the tolerance, including decimal rounding.",
             "One feasible shock    use --json for the exact witness values"]
    for name, label in (("estimate", "Q"), ("heat", "heat"), ("coefficient", "k"), ("reading", "d")):
        value = cert[name]
        lines.append(f"  {label:15} {_interval((value, value), eps)}")
    return lines


def report(result):
    lo, hi = map(_exact, result["reading"])
    a, b = map(_exact, result["coefficient"])
    heading = (f"WP 49   d in [{lo}, {hi}]   k in [{a}, {b}]   M = {_exact(result['mach'])}   "
               f"t = {_exact(result['time'])}   steps = {result['steps']}")
    if not result["feasible"]:
        return heading + "\nNo compressive shock. All readings are at or below 1/2."
    lines = [heading,
             "One shock strength." if result["singleton"] else "A range of shock strengths.",
             "Possible speed signs   " + ", ".join(result["speed_signs"]),
             "Each estimate covers one quantity, including finite-step and rounding error.",
             "The minimum radius is for the exact endpoints. Open marks an unattained endpoint.",
             "Use --json for exact rational covers."]
    for name, band in result["bands"].items():
        # Account for rounding the finite-step midpoint before printing its radius.
        center = _outward(band["cover_center"], False)
        correction = band["cover_center"] - Q(center)
        radius = _outward(band["cover_radius"] + correction, True)
        lines.append(f"\n{LABELS[name]}    {center} +/- {radius}")
        for end in ("lower", "upper"):
            status = "" if band[end + "_attained"] else "   open"
            lines.append(f"  {end:15} {_interval(band[end])}{status}")
        lines.append(f"  minimum radius  {_interval(band['radius'])}")
    if "joint" in result:
        lines.extend(_joint_report(result["joint"]))
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("lower", help="lower reading")
    parser.add_argument("upper", help="upper reading")
    parser.add_argument("--k", nargs=2, default=("0", "0"), metavar=("MIN", "MAX"),
                        help="nonnegative coefficient interval (default 0 0, pressure only)")
    parser.add_argument("--mach", default="0", help="laboratory Mach number (default 0)")
    parser.add_argument("--time", default="1", help="time since passage at the origin (default 1)")
    parser.add_argument("--steps", type=int, default=32, help="bisections per endpoint (default 32)")
    parser.add_argument("--joint", metavar="EPS",
                        help="joint Mach and heat estimate with positive tolerance and its own step count")
    parser.add_argument("--json", action="store_true", help="output exact fractions as JSON strings")
    # Argparse otherwise reads negative fractions and scientific notation as options.
    args = parser.parse_args([" " + s if len(s) > 1 and s[0] == "-" and s[1] in "0123456789."
                              else s for s in sys.argv[1:]])
    try:
        eps = None if args.joint is None else Q(args.joint)
        result = solve(*map(Q, (args.lower, args.upper, *args.k, args.mach, args.time)), args.steps,
                       joint=eps)
        print(json.dumps(result, default=_exact, indent=2) if args.json else report(result))
    except (ValueError, ZeroDivisionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
