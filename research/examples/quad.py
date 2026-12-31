"""WP 54. A computable heat budget and field bounds for the driven planar wave.

  python3 examples/quad.py 5/2 1e-4
  python3 examples/quad.py 7/3 1e-6 --k 2 --flow 3 1/4 -1/2 1/3 0
  python3 examples/quad.py 5/2 1e-3 --trial 2 --noise 1e-25 --json

All numbers are dimensionless. The signal is pressure plus k times shock
heat on the axial front at t=1. R sets a centered tensor quartic test.
All eight entries share the supplied space, time and stopped readouts.

For exact data, the default tries a pressure-only rational square root
when k=0 and otherwise uses the planned number of steps. With noise, each
iterate is checked. Failure to certify a trial does not exclude a solution.

The bounds refer to WP 54's closed wave family, with relative strength > 1.
The bulk field bound uses feedback 1/8 on the forward half of the box.
The Lean kernel does not check this Python translation or its input.
"""
import argparse
from fractions import Fraction as Q
import json
from math import isqrt
import sys

if __package__:
    from . import drive, quad_eval as core, wave
else:
    import drive
    import quad_eval as core
    import wave


class Insufficient(Exception):
    """This trial or sequence did not certify the requested tolerance."""


def _field_pass(state, order, tau):
    return (state["off_band"] <= tau and
            max(state["spacetime_moment"], state["each_slice_moment"])
            <= wave._power(tau, order))


def _probe(k, d, noise, c, box, flow, n, order, tau):
    """Scene.passes, with short circuits for any failed necessary test."""
    if c <= 1:
        return None
    r = Q(3, 4)*(noise+abs(d-drive.response(k, c)))
    if r >= tau:
        return None
    U = c+r
    gain = wave.rational_gain(*box, U, n)
    remaining = tau - (1+sum(gain))*r
    if remaining <= 0:
        return None
    state = wave._field(c, r, box, flow, order, None, None)
    if not _field_pass(state, order, tau):
        return None
    return c, r, U, gain, remaining, state


def _planned(k, d, box, flow, n, order, tau):
    """Select a uniform upper strength and a radius before iteration."""
    _, _, R, phase = box
    M, _, _, b, a = flow
    v = core.cap(k, d)
    U = 1+5*v/4
    S = max(R, M, b, a, U)
    gain = wave.rational_gain(*box, U, n)
    control = wave.state_controls(S, phase, 0)
    L, J = control["gain"], control["jump"]
    price = wave._power(L+J, order)*(R+1)*((2*R)**3+R*(2*R)**2)
    limit = min(Q(1), tau/(1+L), wave._power(tau, order)/(1+price))
    radius = min(v/8, tau/2/(1+sum(gain)), limit)
    return radius, U, S, gain


def _direct(d):
    """Try the rational square root from the pressure-only observation."""
    y = (6*d+1)/4
    a, b = isqrt(y.numerator), isqrt(y.denominator)
    if a*a == y.numerator and b*b == y.denominator:
        return Q(a, b)
    return None


def _search(k, d, noise, trial, planned, adaptive, tau, box, flow, n, order):
    def probe(x):
        nonlocal adaptive
        try:
            return _probe(k, d, noise, x, box, flow, n, order, tau)
        except wave.WorkLimit:
            if trial is not None or noise:
                raise
            # A residual can have a much larger denominator than the planned
            # radius. Only optional probes can be skipped. The planned path
            # still has to pass its own work limits and final budget checks.
            adaptive = False
            return None

    if trial is not None:
        c = drive._rational(trial)
        if c <= 1:
            raise ValueError("trial must exceed 1")
        accepted = probe(c)
        if accepted is None:
            raise Insufficient("supplied trial failed a thermal or field check")
        return "trial", 0, 0, accepted

    # A noisy interval that crosses the sonic endpoint still admits a
    # compressive trial. Every trial is checked against the original d.
    middle = d if d > drive.THRESHOLD else (d+noise+drive.THRESHOLD)/2
    if not planned and not k:
        direct = _direct(middle)
        if direct is not None:
            accepted = probe(direct)
            if accepted is not None:
                return "square", 0, 0, accepted

    r, U, S, gain = _planned(k, middle, box, flow, n, order, tau)
    for count, c in core.refinements(k, middle, r):
        if noise or adaptive:
            accepted = probe(c)
            if accepted is not None:
                return "residual", 4, count, accepted
    if noise:
        raise Insufficient("no tried strength passed the residual and field checks")
    state = wave._field(c, r, box, flow, order, None, S)
    return "planned", 4, count, (c, r, U, gain, tau/2, state)


def solve(k, d, target, *, R=1, flow=wave.ZERO_FLOW, readouts=wave.ZERO_READOUT,
          n=0, order=2, noise=0, trial=None, planned=False, adaptive=False):
    """Compute a certified packet or report why one could not be issued.

    Use ints or Fractions only. Flow is (M,Y,Z,b,a). The strict target
    covers relative Mach error plus the sum of all eight absolute integral
    errors, for common readouts. It also bounds the forward L^order norms
    and the error off the swept band, separately. Additional work and
    outflow bounds are given separately and can exceed the target.
    """
    R, tau, noise = map(drive._rational, (R, target, noise))
    if R <= 0 or tau <= 0 or noise < 0:
        raise ValueError("require positive radius and target, nonnegative noise")
    flow = wave._vector(flow, 5, "flow")
    readouts = wave._vector(readouts, 3, "readouts")
    phase = (abs(flow[1])+abs(flow[2]))*R
    box = (Q(1), 32/(5*R), R, phase)
    k, d, box, flow = wave._inputs(k, d, box, flow, order)
    wave._natural(n, "n")
    if type(planned) is not bool or type(adaptive) is not bool:
        raise TypeError("planned and adaptive must be boolean")
    if (planned and (trial is not None or noise or adaptive)) or (adaptive and trial is not None):
        raise ValueError("choose a trial, adaptive mode, or planned mode with exact data")
    if d+noise <= drive.THRESHOLD:
        raise ValueError("no compressive solution with this signal interval")
    mode, bisect, steps, data = _search(k, d, noise, trial, planned, adaptive, tau, box, flow, n, order)
    c, r, U, gain, remaining, state = data
    heat = core.ledger(R, flow, c, remaining, readouts)
    shock, drag, fluid, solid, slip = heat["values"][:5]
    if min(shock, drag, fluid, slip) <= 0 or solid < 0:
        raise ArithmeticError("invalid physical heat sign")
    bars = tuple(abs(m)*r+v for m, v in zip(gain, heat["loss"], strict=True))
    budget = r+sum(bars)
    if (min(gain) < 0 or c <= 1 or c+r > U or r < 0 or budget >= tau or
            sum(heat["loss"]) >= remaining or not _field_pass(state, order, tau)):
        raise ArithmeticError("packet failed its internal cost checks")

    E = wave.exp_cap(phase, n)
    w = U*(U*U-1)/(U*U+2)
    W = ((Q(19, 16)*E + w*E*phase)*(2*R)**3 +
         w*E*box[1]*R*(2*R)**3)
    return {
        "mode": mode, "bisections": bisect, "newton": steps,
        "k": k, "reading": d, "noise": noise, "target": tau,
        "R": R, "flow": flow, "readouts": readouts, "n": n,
        "center": c, "radius": r, "strength_cap": U, "budget": budget,
        "terms": wave.TERMS, **heat, "bars": bars, "state": state,
        "net_bar": sum(gain)*r + heat["net_loss"],
        "work_bar": W*r + heat["work_loss"],
        "outward_bar": (sum(gain)+W)*r + heat["outward_loss"],
    }


def report(row):
    def interval(name, center, radius):
        low = drive._outward(center-radius, False)
        high = drive._outward(center+radius, True)
        return f"  {name:<21}  [{low}, {high}]   error <= {drive._outward(radius, True)}"

    lines = [
        "WP 54   Driven planar wave     outward-rounded enclosures",
        f"Path   {row['mode']}    bisections {row['bisections']}    Newton {row['newton']}",
        f"Moment bits   {row['bits']}    uniform {row['uniform_bits']} per coordinate",
        f"Mach plus eight errors < {drive._exact(row['target'])}",
        "Computed upper bound   " + drive._outward(row["budget"], True),
        interval("relative Mach", row["center"], row["radius"]),
    ]
    lines.extend(interval(*entry) for entry in
                 zip(row["terms"], row["values"], row["bars"], strict=True))
    lines.append("Separate bounds for signed aggregates")
    lines.extend(interval(key, row[key], row[key+"_bar"]) for key in ("net", "work", "outward"))
    state = row["state"]
    lines.extend((
        f"Forward field with feedback 1/8, order {state['order']}",
        "  off band error (a.e.)   <= " + drive._outward(state["off_band"], True),
        "  space-time moment       <= " + drive._outward(state["spacetime_moment"], True),
        "  each slice moment       <= " + drive._outward(state["each_slice_moment"], True),
        "Heat test is centered in time. Field bounds apply for 0 <= t <= R.",
        "The off-band estimate holds a.e. on each slice and in space-time.",
        "Physical centers are nonnegative. A symmetric error bar can cross zero.",
        "Errors refer to exact rational centers. Use --json for the centers.",
    ))
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("reading", help="axial pressure plus k times shock heat")
    parser.add_argument("target", help="positive absolute tolerance")
    parser.add_argument("--k", default="0", help="nonnegative shock heat coefficient")
    parser.add_argument("--radius", default="1", help="positive quartic radius R")
    parser.add_argument("--flow", nargs=5, default=("0",)*5, metavar=("M", "Y", "Z", "b", "a"))
    parser.add_argument("--readouts", nargs=3, default=("0",)*3, metavar=("SPACE", "TIME", "STOPPED"))
    parser.add_argument("--n", type=int, default=0, help="nonnegative gain refinement index")
    parser.add_argument("--order", type=int, default=2, help="positive field moment order")
    parser.add_argument("--noise", default="0", help="nonnegative absolute reading uncertainty")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--planned", action="store_true", help="exact data, no early termination")
    mode.add_argument("--adaptive", action="store_true", help="check each Newton iterate for early stopping")
    mode.add_argument("--trial", help="check a supplied strength above one")
    parser.add_argument("--json", action="store_true", help="output rational values as exact strings")
    args = parser.parse_args([" "+s if len(s) > 1 and s[0] == "-" and s[1] in "0123456789."
                              else s for s in sys.argv[1:]])
    q = wave._number
    try:
        row = solve(q(args.k), q(args.reading), q(args.target), R=q(args.radius),
                    flow=map(q, args.flow), readouts=map(q, args.readouts),
                    n=args.n, order=args.order, noise=q(args.noise),
                    trial=None if args.trial is None else q(args.trial), planned=args.planned, adaptive=args.adaptive)
        print(json.dumps(row, default=drive._exact, indent=2) if args.json else report(row))
    except Insufficient as exc:
        parser.exit(4, f"no certificate issued. {exc}. This does not imply nonexistence.\n")
    except wave.WorkLimit as exc:
        parser.exit(3, f"work limit reached, no certificate issued. {exc}\n")
    except (ValueError, ZeroDivisionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
