"""WP 50. Bound the least uniform error radius for a thermal transfer.

Examples:
  python3 examples/transport.py 1/16 1/128 1/100
  python3 examples/transport.py 1/100 1/300 1/100 --signed --json
  python3 examples/transport.py singular 1/256 5/256 1/48

With delta = 0, use singular M R B. This checks whether energy tolerance R
and exchange power tolerance B work simultaneously for every numerical
partition under a combined error budget M. See the singular --help page.

For positive delta the input residual tolerance and the requested width of the output interval
are different quantities. A successful interval [L,U] certifies the uniform
error bound U. No smaller radius than L suffices for the whole class.
The model uses a material tube on [0,1] with known nominal mechanics.
The forward transfer is nondecreasing along material paths and capped at
1/4. Signed mode uses one common transfer history with no monotonicity,
range or wall constraint.

The integer arithmetic follows Kasumi.TransportGrid.compute. Lean checks
the underlying rational algorithm. The Python evaluator is tested separately.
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


DEFAULT_MAX_CELLS = 1024
QUARTER = Q(1, 4)


def _inputs(delta, tolerance, forward):
    if type(forward) is not bool:
        raise TypeError("forward must be a boolean")
    d, r = map(drive._rational, (delta, tolerance))
    if not 0 < d <= QUARTER or r < 0:
        raise ValueError("expected 0 < delta <= 1/4 and nonnegative residual tolerance")
    return d, r


def _closed(d, r, forward):
    """The shortcuts in TransportGrid.closedValue, in the same order."""
    if not r:
        return Q(0)
    if forward:
        if r >= QUARTER:
            return QUARTER
        if 27*d*d <= 256*r*r and r <= d/10 + Q(1, 400):
            return Q(1, 64) + d/4
    elif (d/4 <= r <= d/8 + Q(1, 256)
          or (r >= Q(1, 2) and 9 <= (1 + 8*d)*(1 + 4*r*r))):
        return Q(1, 64) + r
    return None


def _speeds(n):
    # At label i/n, the two interval speeds on [t/n, (t+1)/n] are
    # i*low_num/low_den and i*high_num/high_den.
    n2 = n*n
    return tuple((t*n2, (n2+(t+1)**2)**2, (t+1)*n2, (n2+t*t)**2)
                 for t in range(n))


def _evolve(speeds, D, d, i, forcing, positive):
    """Enclose a terminal profile using integers throughout the time loop.

    The current state bounds are lo/D, hi/D. With forcing s/R and time
    step 1/n, multiply a derivative by D/n before integer rounding.
    Each upper rounding adds one unit, even for an exact grid point.
    """
    n = len(speeds)
    s, R = forcing.numerator, forcing.denominator
    unit, bias = n*R, D*s
    base = D*unit
    shift = 0 if positive else min(0, bias)
    # For x = state / (base*c), D²(d² + active(x)) is exactly
    # (square*c + mult*clamp(state,0,base*c)) / (divisor*c).
    square = (D*d.numerator)**2 * unit
    divisor = d.denominator**2 * unit
    mult = D*d.denominator**2
    lo = hi = 0
    for jl, dl, jh, dh in speeds:
        # Widen over the entire step using the 9/16 shape bound.
        # The lower and upper denominators are base and base*c.
        low_num, high_num = i*jl*R, i*jh*R
        c = 16*dh
        wide_lo = lo*unit + shift
        wide_hi = hi*unit*c + D*max(0, 9*high_num+s*c)
        upper_scale = base*c

        # Clamp both states to [0,1] for the square root.
        a = 0 if wide_lo <= 0 else base if wide_lo >= base else wide_lo
        b = 0 if wide_hi <= 0 else upper_scale if wide_hi >= upper_scale else wide_hi
        lower_root = isqrt((square + mult*a) // divisor)
        upper_root = isqrt((square*c + mult*b) // (divisor*c)) + 1

        # Multiply each speed by the cutoff at the opposite endpoint.
        # The cutoff is one throughout the common range up to 1/4.
        if 4*wide_hi > upper_scale:
            low_num *= max(0, 2*upper_scale-4*wide_hi)
            dl *= upper_scale
        if 4*wide_lo > base:
            high_num *= max(0, 2*base-4*wide_lo)
            dh *= base
        u = (low_num*lower_root + bias*dl) // (dl*unit)
        v = (high_num*upper_root + bias*dh) // (dh*unit)
        # max(0, floor(x)) = floor(max(0, x)), also for negative x.
        lo += 0 if positive and u < 0 else u
        hi += (0 if positive and v < 0 else v) + 1
    return Q(lo, D), Q(hi, D)


def _grid(d0, d1, r0, r1, n, D, forward):
    speeds = _speeds(n)
    single = d0 == d1 and r0 == r1
    lo = hi = None
    for i in range(n+1):
        a = Q(i, n)
        x0 = d0*a/4 + a*a/64
        x1 = d1*a/4 + a*a/64
        y0 = _evolve(speeds, D, d0, i, r0, False)
        z0 = _evolve(speeds, D, d0, i, -r1, forward)
        # In mixedNode the lower profile uses the opposite uncertainty
        # corner because the forcing enters that profile with a minus sign.
        y1 = y0 if single else _evolve(speeds, D, d1, i, r1, False)
        z1 = z0 if single else _evolve(speeds, D, d1, i, -r0, forward)
        top_lo = min(QUARTER, y0[0]) if forward else y0[0]
        top_hi = min(QUARTER, y1[1]) if forward else y1[1]
        left = max(top_lo-x1, x0-z1[1])
        right = max(top_hi-x0, x1-z0[0])
        lo = left if lo is None else max(lo, left)
        hi = right if hi is None else max(hi, right)
    return lo, hi + Q(3, 32*n)


def mixed(delta_bounds, tolerance_bounds, cells, *, forward=True, denominator=None):
    """Enclose all radii for parameters in two closed rational intervals.

    Use the fixed grid TransportGrid.mixed with N=M=cells. The grid is
    explicit and costs O(cells²) integer operations. This function makes
    no claim that uncertain inputs achieve any prescribed output width.
    """
    if type(cells) is not int or (denominator is not None and type(denominator) is not int):
        raise TypeError("integer cells and denominator required")
    D = 65536*cells**2 if denominator is None else denominator
    if cells <= 0 or D <= 0:
        raise ValueError("cells and denominator must be positive")
    d0, d1 = delta_bounds
    r0, r1 = tolerance_bounds
    d0, r0 = _inputs(d0, r0, forward)
    d1, r1 = _inputs(d1, r1, forward)
    if d0 > d1 or r0 > r1:
        raise ValueError("parameter intervals must be ordered")
    return _grid(d0, d1, r0, r1, cells, D, forward)


def solve(delta, tolerance, width, *, forward=True, extra=None, max_cells=DEFAULT_MAX_CELLS):
    """Compute a strict-width enclosure or report that the grid budget ran out.

    Inputs are integers or Fractions. In forward mode, extra is an optional
    bound on the combined flux-divergence and supply discrepancy. Effective
    tolerance is tolerance + extra. The initial data are exact.

    A budget result with bounds still provides an enclosure, but the width
    target was missed. If no grid fit the budget, bounds is None.
    """
    d, r = _inputs(delta, tolerance, forward)
    width = drive._rational(width)
    if width <= 0:
        raise ValueError("width must be positive")
    if extra is not None and not forward:
        raise ValueError("extra is only available in forward mode")
    extra = Q(0) if extra is None else drive._rational(extra)
    if extra < 0:
        raise ValueError("extra must be nonnegative")
    if type(max_cells) is not int:
        raise TypeError("max_cells must be an integer")
    if max_cells < 0:
        raise ValueError("max_cells must be nonnegative")
    total = r + extra
    result = dict(delta=d, tolerance=r, extra=extra, effective_tolerance=total,
                  forward=forward, requested_width=width, max_cells=max_cells)
    value = _closed(d, total, forward)
    n, bounds = 0, None
    if value is not None:
        bounds = value, value
        status = "exact"
    else:
        next_n = 8
        while next_n <= max_cells:
            n = next_n
            # Even an exact label scan adds a positive margin. Skip a
            # provably insufficient grid unless it is the last affordable one.
            if Q(3, 32*n) >= width and 2*n <= max_cells:
                next_n *= 2
                continue
            bounds = _grid(d, d, total, total, n, 65536*n*n, forward)
            if bounds[1] - bounds[0] < width:
                status = "enclosed"
                break
            next_n *= 2
        else:
            status = "budget"
            result["next_cells"] = next_n
    return dict(result, status=status, cells=n, bounds=bounds,
                width=None if bounds is None else bounds[1] - bounds[0],
                middle=None if bounds is None else (bounds[0]+bounds[1])/2)


def report(result):
    """Round endpoints outwards, preserving the strict target on success."""
    mode = "forward" if result["forward"] else "signed"
    lines = [f"WP 50   thermal transfer on the material tube   {mode}",
             "Regularization delta   " + drive._exact(result["delta"]),
             "Residual tolerance   " + drive._exact(result["tolerance"]),
             "Requested width   " + drive._exact(result["requested_width"])]
    if result["extra"]:
        lines.append("Additional flux and supply budget   " + drive._exact(result["extra"]))
        lines.append("Effective tolerance   " + drive._exact(result["effective_tolerance"]))
    if result["status"] == "exact":
        lines.append("Exact formula   no grid needed")
    elif result["cells"]:
        lines.append(f"Subdivisions per axis   {result['cells']}   time and material label")
    if result["status"] == "budget":
        lines.append("Width target NOT met within the grid budget.")
        lines.append(f"Next grid needs --max-cells {result['next_cells']} or more.")
        if result["bounds"] is None:
            lines.append("No enclosure computed.")
            return "\n".join(lines)
        target = None
    else:
        target = result["requested_width"]
    lines.append("Least uniform radius   " + drive._interval(result["bounds"], target))
    lines.append("Uniform error bound   " + drive._exact(result["bounds"][1]))
    lines.append("Exact interval width   " + drive._exact(result["width"]))
    if target is not None and result["width"]:
        lines.append("Midpoint estimate   " + drive._exact(result["middle"]))
        lines.append("Midpoint error at most   " + drive._exact(result["width"]/2))
    return "\n".join(lines)


def certify(budget, energy, power):
    """Exact test of ThermalShadow.Uniform with one physical solution per trial.

    The budget bounds initial error plus the original row tolerance plus
    the flux and supply discrepancy. It does not specify a fixed split.
    A negative decision rejects a uniform guarantee for the class.
    """
    m, r, b = map(drive._rational, (budget, energy, power))
    if not 0 <= m <= Q(1, 16):
        raise ValueError("combined budget must be in [0, 1/16]")
    # Keep the sign of r-m and strict positivity, including at m = 0.
    energy_ok = r > 0 and r >= m and 16*(r-m)**2 >= m
    power_ok = b > 0 and 256*b*b >= 27*m
    return dict(budget=m, energy=r, power=b, energy_ok=energy_ok,
                power_ok=power_ok, uniform=energy_ok and power_ok)


def _singular(args):
    parser = argparse.ArgumentParser(
        prog="transport.py singular", allow_abbrev=False,
        description="Test two uniform tolerances for delta = 0 on the material tube. "
                    "Each numerical trial may use one exact physical solution. "
                    "Exit code 1 means the joint guarantee fails for the class.")
    parser.add_argument("budget", help="upper bound in [0,1/16] on the sum of initial, "
                        "row and flux/supply tolerances")
    parser.add_argument("energy", help="absolute tolerance on each of the two energies")
    parser.add_argument("power", help="absolute tolerance on constitutive exchange power")
    parser.add_argument("--json", action="store_true", help="exact fractions as JSON strings")
    values = parser.parse_args(args)
    try:
        result = certify(*map(Q, (values.budget, values.energy, values.power)))
    except (ValueError, ZeroDivisionError) as exc:
        parser.error(str(exc))
    if values.json:
        print(json.dumps(result, default=drive._exact, indent=2))
    else:
        print("WP 50   singular heat exchange   combined budget", drive._exact(result["budget"]))
        for key, name in (("energy", "Energy per phase"), ("power", "Exchange power")):
            print(name, drive._exact(result[key]),
                  "sufficient" if result[key+"_ok"] else "insufficient")
        print("One physical solution per trial   " +
              ("guaranteed" if result["uniform"] else "no uniform guarantee"))
    return 0 if result["uniform"] else 1


def main():
    # Keep negative fractions and exponents from being treated as flags.
    argv = [" " + s if len(s) > 1 and s[0] == "-" and s[1] in "0123456789."
            else s for s in sys.argv[1:]]
    if argv[:1] == ["singular"]:
        return _singular(argv[1:])
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("delta", help="regularization parameter in (0, 1/4]")
    parser.add_argument("tolerance", help="nonnegative bound on the original row residuals")
    parser.add_argument("width", help="strictly positive target interval width")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--signed", action="store_true",
                      help="one common transfer history without forward or wall constraints")
    mode.add_argument("--extra", metavar="XI",
                      help="forward mode only, additional flux and supply error budget")
    parser.add_argument("--max-cells", type=int, default=DEFAULT_MAX_CELLS,
                        help=f"maximum subdivisions per axis (default {DEFAULT_MAX_CELLS}, "
                             "0 permits exact formulas only). Work grows quadratically. "
                             "Exit code 3 indicates that the width target was missed.")
    parser.add_argument("--json", action="store_true", help="exact fractions as JSON strings")
    args = parser.parse_args(argv)
    try:
        extra = None if args.extra is None else Q(args.extra)
        result = solve(*map(Q, (args.delta, args.tolerance, args.width)),
                       forward=not args.signed, extra=extra, max_cells=args.max_cells)
        print(json.dumps(result, default=drive._exact, indent=2) if args.json else report(result))
    except (ValueError, ZeroDivisionError) as exc:
        parser.error(str(exc))
    return 3 if result["status"] == "budget" else 0


if __name__ == "__main__":
    sys.exit(main())
