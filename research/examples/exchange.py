"""WP 46. Compare two three-phase energy profiles using exact rational arithmetic.

This Python evaluator illustrates the Lean theorems in exchange.lean. The Python
code itself is outside the formal proof.
"""
import argparse
from fractions import Fraction as Q


def query(delta, t=1, x=0, y=0, z=0):
    """Evaluate the active solution and test the stopped field under the active law."""
    if any(type(a) not in (int, Q) for a in (delta, t, x, y, z)):
        raise TypeError("use integers or Fractions")
    delta, t, x, y, z = map(Q, (delta, t, x, y, z))
    if not 0 <= delta <= Q(1, 2):
        raise ValueError("delta must be in [0, 1/2]")
    if not 0 <= t <= 1:
        raise ValueError("time must be in [0, 1]")
    if max(abs(x), abs(y), abs(z)) > 1:
        raise ValueError("each coordinate must be in [-1, 1]")

    beta = (1 - x*x) * (1 - y*y) * (1 - z*z)
    a = beta * t*t
    gap = a*a + 2*delta*a
    active = (1 + gap, 4 - gap/2, 4 - gap/2)
    stopped = (1, 4, 4)
    # The stopped derivative is zero. Subtract the active power at gas energy 1.
    power = 4*t*beta*delta
    residual = (-power, power/2, power/2)
    terminal = 1 + 2*delta
    high = 4*t*beta*(a + delta)
    rate = (high, -high/2, -high/2)
    return {
        "delta": delta,
        "point": (t, x, y, z),
        "active": active,
        "stopped": stopped,
        "residual": residual,
        "gap": gap,
        "power": rate,
        "energyRange": intervals(stopped, active),
        "powerRange": intervals((0, 0, 0), rate),
        "minimumK": 2/delta if delta else None,
        "maxResidual": 4*delta,
        "terminalGap": terminal,
        "pairRadius": terminal/2,
    }


def intervals(first, last):
    """Sharp marginal ranges for the law class in Section 10 of WP 46."""
    return tuple((min(a, b), max(a, b)) for a, b in zip(first, last, strict=True))


def worst_errors(ranges, estimate):
    """Exact componentwise worst errors, with all candidate solutions included."""
    estimate = tuple(estimate)
    if any(type(a) not in (int, Q) for a in estimate):
        raise TypeError("use integers or Fractions")
    return tuple(max(abs(a - v), abs(b - v))
                 for (a, b), v in zip(ranges, estimate, strict=True))


def format_ranges(ranges):
    return "  ".join(f"[{a}, {b}]" for a, b in ranges)


def format_tuple(values):
    return "(" + ", ".join(map(str, values)) + ")"


def report(r):
    status = ("Two exact solutions of the same law (nonunique)" if r["delta"] == 0
              else "Active solution vs. stopped approximation under the active law")
    k = r["minimumK"] if r["minimumK"] is not None else "no finite K"
    return f"""WP 46   delta = {r['delta']}
{status}
(t, x, y, z) = {format_tuple(r['point'])}
Phase order   (gas, liquid, solid)
Active energies       {format_tuple(r['active'])}   sum = {sum(r['active'])}
Stopped energies      {format_tuple(r['stopped'])}   sum = {sum(r['stopped'])}
Gas energy gap here   {r['gap']}
Stopped energy residuals (derivative minus active law at the stopped state)
  {format_tuple(r['residual'])}   sum = {sum(r['residual'])}
Other 48 residuals    0

All admitted laws in Section 10 at this point
Energy ranges          {format_ranges(r['energyRange'])}
Power ranges           {format_ranges(r['powerRange'])}
The three components are coupled. Endpoints are attained by the two paths.

Whole space-time box under the active law
Minimum state Lipschitz K          {k}
Maximum stopped residual magnitude {r['maxResidual']}
Gas gap at terminal center         {r['terminalGap']}

Uniform energy error over all phases, locations and times
Minimax radius (two paths only)    {r['pairRadius']}
Minimax radius (Section 10 class)  {r['pairRadius']}"""


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False,
                                     usage="%(prog)s delta [--point t x y z]")
    parser.add_argument("delta", help="rational regularization width in [0, 1/2]")
    # Consume the final four arguments verbatim so negative fractions work.
    parser.add_argument("--point", nargs=argparse.REMAINDER, default=["1", "0", "0", "0"],
                        help="t x y z as integers, fractions or decimals (default 1 0 0 0)")
    args = parser.parse_args()
    if len(args.point) != 4:
        parser.error("--point requires t x y z")
    try:
        print(report(query(Q(args.delta), *map(Q, args.point))))
    except (ValueError, ZeroDivisionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
