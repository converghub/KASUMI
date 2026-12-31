"""WP 53. Sensitivity of a driven shock in an eleven-constituent mixture.

Use dimensionless integers, decimals or fractions on the command line.
For example, use --box 1 1 1 0 with the default zero transverse phase.

  python3 examples/wave.py 5/2 1/10000 --joint --at 1/4 --box 1 1 1 0
  python3 examples/wave.py 5/2 --trial 2 --noise 1e-6 --box 1 1 1 0

The signal uses the downstream gas pressure trace plus k times the
shock heat density at (t, p2, p3) = (1, 0, 0) on the moving sheet.

The eight bounds compare exact tested integrals. They require a compactly
supported C1 test with |test| <= B and derivative norm <= D on all spacetime.
Its support must lie in [-R,R]^4. The phase cap must cover (|Y|+|Z|)*R.
Supply signed differences of readouts and independent quadrature allowances
separately. The state estimates apply on the forward part of the window
with feedback coefficient 1/8. The Python evaluator, inputs and display
are outside the Lean proofs.
"""
import argparse
from dataclasses import dataclass
from fractions import Fraction as Q
import json
from math import ceil, factorial
import sys

if __package__:
    from . import drive, drive_window
else:
    import drive
    import drive_window


TERMS = ("shock", "drag", "fluid_viscosity", "solid_viscosity", "slip",
         "space_minus_growth", "time_minus_space", "stopped_minus_time")
DEFAULT_STEPS = 2048
MAX_POWER_BITS = 65536
ZERO_FLOW = (0, 0, 0, 0, 0)
ZERO_READOUT = (0, 0, 0)
ZERO_QUADRATURE = (0,)*8


class WorkLimit(Exception):
    """The requested exact calculation exceeds an evaluator budget."""


def _natural(x, name):
    if type(x) is not int:
        raise TypeError(f"{name} must be an integer")
    if x < 0:
        raise ValueError(f"{name} must be nonnegative")
    return x


def _power(q, n):
    """Bound the bit length before building a large exact power."""
    if q and abs(q) != 1:
        bits = max(q.numerator.bit_length(), q.denominator.bit_length())
        if n*bits > MAX_POWER_BITS:
            raise WorkLimit(f"power exceeds the {MAX_POWER_BITS}-bit work estimate")
    return q**n


def exp_cap(phase, n=0):
    """Heating.expCap for the thermal integrals."""
    A = drive._rational(phase)
    if A < 0:
        raise ValueError("phase cap must be nonnegative")
    N = (A // 1 + 1)*(_natural(n, "n") + 1)
    return _power(1 / (1-A/N), N)


def rounded_exp(phase):
    """Bound.roundedExp for the state. Round up once, after multiplication."""
    A = drive._rational(phase)
    if A < 0:
        raise ValueError("phase cap must be nonnegative")

    def series(u):
        return (sum(u**m / factorial(m) for m in range(12))
                + u**12*13 / (factorial(12)*12))

    whole = A // 1
    total = _power(series(Q(1)), whole) * series(A-whole)
    return Q(ceil(10**6*total), 10**6)


def rational_gain(B, D, R, A, u, n=0):
    """Heating.rationalGain, with the eight entries in Flow.eight order."""
    B, D, R, A, u = map(drive._rational, (B, D, R, A, u))
    if min(B, D, R) < 0 or u < 1:
        raise ValueError("require nonnegative test bounds and upper strength >= 1")
    E = exp_cap(A, n)
    H, P = drive.heat(u), drive.pressure(u)
    footprint, volume = (2*R)**3, (2*R)**4
    sweep = R*footprint
    shock = (2*u*u*E/3 + H*E*A)*B*footprint + H*E*D*sweep
    drag = ((20*u*E*(E+u*E*A)+48*u*E)*B*volume
            + 20*u*E*(4*(u-1)*E/3)*B*sweep)
    growth = (4*u/3+R)*D*volume + (P-Q(1, 2))*D*sweep
    return shock, drag, Q(0), Q(0), 2*D*sweep, growth, Q(0), Q(0)


@dataclass(frozen=True)
class _Budget:
    """Bound.Budget, a magnitude and a Lipschitz bound in strength."""
    value: Q
    slope: Q = Q(0)

    def __add__(self, b):
        return _Budget(self.value+b.value, self.slope+b.slope)

    def __mul__(self, b):
        return _Budget(self.value*b.value, self.slope*b.value+self.value*b.slope)

    def difference(self, b):
        # Used only for differences of nonnegative quantities.
        return _Budget(max(self.value, b.value), self.slope+b.slope)

    def square(self):
        return self*self


def _join(*entries):
    return _Budget(max(e.value for e in entries), max(e.slope for e in entries))


def _state(R, A, E, D):
    """Assemble the twelve output budgets, then bound the same-strength jump."""
    cap = _Budget
    wave, profile = cap(R, 1), cap(E, E*A)
    frame = cap(R)+wave
    dist = cap(R)+frame*cap(R)
    stream = wave*profile
    slip = stream.difference(wave)
    relative = _join(slip, wave, cap(R*R))
    speed = relative+cap(R)
    load = stream.difference(cap(3)*wave) + cap(11)*relative
    heat = (cap(2)*stream.square()+cap(8)*slip.square()
            + cap(16)*wave.square()+cap(88*R**4))

    # Gas, sliding sheets and shears. The thermal state replaces seed energy.
    p = drive.pressure(R)
    density = _join(cap(3, Q(4, 3))*profile.square(), cap(1))
    velocity = _join(frame+stream, frame, dist+cap(Q(3, 2)), cap(R+R*R))
    sliding = cap(2+R)+cap(Q(1, 2))*cap(2, dist.slope)
    caloric = _join(sliding, cap(1+R**3)+cap(1, Q(3, 4)))
    energy = _join(cap(p, (4*R+2)/9)*profile.square(), caloric)
    pressure = _join(cap(p, 4*R/3), cap(1))
    flux = cap(Q(1, 2))+dist*heat
    deformation = cap(R**2)
    stored = cap(3+R**4)
    viscosity = _join(cap(1), cap(R))+dist*load
    stress = _join(pressure, cap(1+R+6*R**4))+dist*load
    supply = cap(2)*(dist+cap(Q(1, 2)))+speed*load+heat+cap(Q(3, 16), Q(5, 4))
    entropy = _join(cap(p, 4*R/27)*profile.square().square(),
                    cap(max(1, caloric.value), 2*caloric.slope))
    transfer = cap(2)+relative+relative
    out = _join(density, velocity, energy, pressure, flux, deformation,
                stored, viscosity, stress, supply, entropy, transfer)

    # Spread.side. D bounds c-1 only at the estimated strength c.
    du = min(4*D/3, 2*R/3)*E
    df = 10*du
    dh = du*max(20*R*E, 16*R)
    dp = 2*(R+1)*D/3
    ds = min(16*D**3/27, 2*(R+1)*D/27)*E**4
    side = max(min(4*D/3, 2)*E**2, du, Q(1),
               (R+1)*D*E**2/3, Q(2), dp, 1+dist.value*dh,
               dist.value*df, dp+dist.value*df,
               2+du*load.value+speed.value*df+dh, ds, Q(4), 2*du)
    return {"size": R, "phase": A, "exposure": E, "excess": D,
            "gain": out.slope, "jump": 2*out.value, "side": side,
            "refined_jump": min(2*out.value, side)}


def state_controls(size, phase, excess, *, exposure=None):
    """Rational coefficients L, J and refined J in Bound.refined_controls.

    Size must bound strength, coordinates, M, b and a in absolute value.
    Phase must bound |-Z*p2+Y*p3|. A supplied exponential bound must be
    at least rounded_exp(phase). Excess must bound center minus one.
    """
    R, A, D = map(drive._rational, (size, phase, excess))
    if R < 1 or A < 0 or D < 0:
        raise ValueError("require size >= 1, phase >= 0 and excess >= 0")
    E = rounded_exp(A)
    if exposure is not None:
        supplied = drive._rational(exposure)
        if supplied < E:
            raise ValueError("exposure below the verified exponential majorant")
        E = supplied
    return _state(R, A, E, D)


def _area(s):
    """Normalized signed integral of the clipped front over [0, 1]."""
    if abs(s) <= 1:
        return s/2
    return (1 if s > 0 else -1) - 1/(2*s)


def _speed(y):
    if abs(y) <= Q(1, 2):
        return 2*y
    return 1/(2*(1-y)) if y > 0 else -1/(2*(1+y))


def _clip(s, radius):
    return min(radius, max(-radius, s))


def _maximum(s, u):
    # s <= u. Crossing waves separate up to the final time. With equal
    # direction, separation peaks when the faster wave reaches the wall.
    if s >= 0:
        return (u-s)/max(Q(1), u)
    if u <= 0:
        return (u-s)/max(Q(1), -s)
    return _clip(u, Q(1)) - _clip(s, Q(1))


def alignment(M, lower, upper, R):
    """Best binary classification over the full interval, excluding Mach one.

    This strength minimizes integrated side mismatch on the forward box.
    It does not replace the center used to evaluate thermal or state errors.
    """
    M, lower, upper, R = map(drive._rational, (M, lower, upper, R))
    if min(M, R) < 0 or lower < 1 or upper <= 1 or upper < lower:
        raise ValueError("require M,R >= 0 and 1 <= lower <= upper with upper > 1")
    high, low = _area(M-lower), _area(M-upper)
    v = M-_speed((high+low)/2)
    return {"lower": lower, "upper": upper, "open_lower": lower == 1,
            "strength": v, "loss": (high-low)/2 * R**2 * (2*R)**2}


def geometry(M, c, r, R, *, at=None):
    """Sharp geometric losses for the radius interval, clipped to strengths > 1."""
    M, c, r, R = map(drive._rational, (M, c, r, R))
    if min(M, r, R) < 0 or c <= 1:
        raise ValueError("require M,r,R >= 0 and center > 1")
    bounds = alignment(M, max(Q(1), c-r), c+r, R)
    low, speed, high = M-c-r, M-c, M-bounds["lower"]

    def reach(f):
        return max(f(high)-f(speed), f(speed)-f(low))

    total = reach(_area) * R**2 * (2*R)**2
    instant = R * max(_maximum(low, speed), _maximum(speed, high)) * (2*R)**2
    result = {"spacetime": total, "each_slice": instant, "alignment": bounds}
    if at is not None:
        t = drive._rational(at)
        result["time"] = t
        result["in_forward_box"] = 0 <= t <= R
        result["fixed_slice"] = (reach(lambda s: _clip(s*t, R)) * (2*R)**2
                                 if result["in_forward_box"] else Q(0))
    return result


def _field(c, r, box, flow, order, at, size):
    """Bounds for any compact subset of the forward part of the support box."""
    _, _, R, A = box
    M, _, _, b, a = flow
    required = max(R, M, b, a, c+r)
    if size is None:
        size = required
    if required > size:
        raise ArithmeticError("state size does not enclose the strength interval")
    control = state_controls(size, A, c-1)
    smooth = control["gain"]*r
    base = _power(smooth, order)
    fee = _power(smooth+control["refined_jump"], order) - base
    geom = geometry(M, c, r, R, at=at)
    volume = (2*R)**3
    state = {**control, "feedback": Q(1, 8), "off_band": smooth, "order": order,
             "geometry": geom,
             "spacetime_moment": base*R*volume + fee*geom["spacetime"],
             "each_slice_moment": base*volume + fee*geom["each_slice"]}
    if at is not None:
        state["fixed_slice_moment"] = base*volume + fee*geom["fixed_slice"]
    return state


def _joint(order, box, flow, d, tau, amplification):
    """Wave.amount with a known size bound before the first bisection."""
    _, _, R, A = box
    M, _, _, b, a = flow
    size = max(R, M, b, a, 2+d)
    control = state_controls(size, A, 0)
    L, J = control["gain"], control["jump"]
    price = _power(L+J, order) * (R+1) * ((2*R)**3 + R*(2*R)**2)
    power = _power(tau, order)
    limit = min(Q(1), tau/(1+L), power/(1+price))
    amount = min(tau, limit*amplification)
    return {"size": size, "price": price, "limit": limit,
            "heat_target": amount, "norm_target": tau, "moment_target": power}


def _vector(values, length, name):
    values = tuple(map(drive._rational, values))
    if len(values) != length:
        raise ValueError(f"{name} requires {length} entries")
    return values


def _inputs(k, d, box, flow, order):
    k, d = map(drive._rational, (k, d))
    box = _vector(box, 4, "box")
    flow = _vector(flow, 5, "flow")
    B, D, R, A = box
    M, Y, Z, b, a = flow
    if min(k, B, D, R, M, b, a) < 0:
        raise ValueError("k, B, D, R, M, b and a must be nonnegative")
    if A < (abs(Y)+abs(Z))*R:
        raise ValueError("phase cap must be at least (|Y|+|Z|)R")
    if not _natural(order, "moment order"):
        raise ValueError("moment order must be positive")
    return k, d, box, flow


def _evaluate(k, d, c, r, box, flow, n, order, delta, quadrature, at, size=None):
    """Use one strength window for the heat and state estimates."""
    s, t, p = _vector(delta, 3, "readout delta")
    reading = (Q(0),)*5+(s, t-s, p-t)
    quad = _vector(quadrature, 8, "quadrature")
    if min(quad) < 0:
        raise ValueError("quadrature allowances must be nonnegative")
    gain = rational_gain(*box, c+r, n)
    mechanical = tuple(v*r for v in gain)
    bars = tuple(v+abs(e)+q for v, e, q in zip(mechanical, reading, quad))
    state = _field(c, r, box, flow, order, at, size)
    return {
        "k": k, "reading": d, "box": box, "flow": flow, "n": n,
        "center": c, "radius": r, "strength_upper": c+r,
        "response_residual": abs(drive.response(k, c)-d),
        "heat": {"terms": TERMS, "gain": gain, "parameter": mechanical,
                 "readout_shift": reading, "quadrature": quad, "upper": bars,
                 "mach_and_same_readout": r+sum(mechanical),
                 "mach_and_adjusted": r+sum(bars)},
        "state": state, "state_status": "forward" if c-r > 1 else "forward_open_sonic",
    }


def solve(k, d, tau, box, *, flow=ZERO_FLOW, n=0, order=2,
          delta=ZERO_READOUT, quadrature=ZERO_QUADRATURE, max_steps=DEFAULT_STEPS,
          joint=False, at=None):
    """Heating.solve with an exact signal d and error target tau.

    box = (B, D, R, A) gives test magnitude, derivative norm, support radius
    and phase cap. flow = (M, Y, Z, b, a). delta consists of three signed
    changes e-f for space, time and stopped readouts. The strict target is
    for |x-center| plus the eight integral errors with identical readouts.
    It excludes delta and quadrature. With joint=True, the same tau also
    bounds the forward space-time and each-slice L^order norms, plus
    off-band errors, under the feedback 1/8 hypothesis. "at" is an
    optional rational time. Physical inputs must be integers or Fractions.
    """
    k, d, box, flow = _inputs(k, d, box, flow, order)
    tau = drive._rational(tau)
    if d <= drive.THRESHOLD or tau <= 0:
        raise ValueError("require exact reading > 1/2 and tolerance > 0")
    _natural(max_steps, "max_steps")
    amplification = 1 + sum(map(abs, rational_gain(*box, 1+d, n)))
    if type(joint) is not bool:
        raise TypeError("joint must be a boolean")
    allocation = _joint(order, box, flow, d, tau, amplification) if joint else None
    amount = allocation["heat_target"] if allocation else tau
    tolerance = amount / amplification
    # Predict runSteps before entering the exact bisection in WP 49.
    cap = drive_window._cap(k, 1+d)
    r = min(tolerance, (d-drive.THRESHOLD)/(4*cap))
    steps = max(1, (cap*d // r).bit_length())
    if steps > max_steps:
        raise WorkLimit(f"requires {steps} bisections, maximum is {max_steps}")
    window = drive_window.validate(k, d, tolerance)
    c = window["center"]
    if (r, steps) != (window["radius"], window["steps"]):
        raise ArithmeticError("inconsistent WP 49 bisection window")
    result = _evaluate(k, d, c, r, box, flow, n, order, delta, quadrature, at,
                       allocation["size"] if allocation else None)
    if allocation:
        field = result["state"]
        if (field["off_band"] > tau or
                max(field["spacetime_moment"], field["each_slice_moment"])
                > allocation["moment_target"]):
            raise ArithmeticError("state certificate exceeded the allocated budget")
        result["joint"] = allocation
    # solve_spec gives a strict bound on the exact same-readout error.
    # The conservative rational upper bound can equal tau.
    if result["heat"]["mach_and_same_readout"] > amount:
        raise ArithmeticError("thermal certificate exceeded the allocated budget")
    return {**result, "mode": "solve", "target": tau, "amplification": amplification,
            "tolerance": tolerance, "steps": steps}


def residual(k, d, noise, trial, box, *, flow=ZERO_FLOW, n=0, order=2,
             delta=ZERO_READOUT, quadrature=ZERO_QUADRATURE, at=None):
    """Heating.errorBar at a supplied trial strength with |signal-d| <= noise.

    A window reaching the sonic limit is intersected with strengths > 1.
    The true and trial shocks must each be strictly supersonic.
    """
    k, d, box, flow = _inputs(k, d, box, flow, order)
    noise, trial = map(drive._rational, (noise, trial))
    if noise < 0 or trial <= 1:
        raise ValueError("require noise >= 0 and trial strength > 1")
    if d+noise <= drive.THRESHOLD:
        raise ValueError("no compressive shock within the stated reading error")
    r = Q(3, 4)*(noise+abs(d-drive.response(k, trial)))
    result = _evaluate(k, d, trial, r, box, flow, n, order, delta, quadrature, at)
    return {**result, "mode": "residual", "noise": noise}


def report(result):
    def up(value):
        return drive._outward(value, True)

    lines = ["WP 53   Conditional bounds for the supplied C1 test envelopes",
             f"Relative Mach center   {drive._exact(result['center'])}",
             f"Relative Mach radius   {drive._exact(result['radius'])}"]
    if result["mode"] == "solve":
        lines.append(f"Bisections            {result['steps']}")
        lines.append("Mach and eight exact same-readout terms together < "
                     + drive._exact(result["target"]))
    else:
        lines.append("Assumed signal error <= " + drive._exact(result["noise"]))
    lines.extend(("", "Absolute error upper bounds for the eight tested terms",
                  "Includes supplied readout changes and quadrature allowances."))
    heat = result["heat"]
    for name, value in zip(TERMS, heat["upper"]):
        lines.append(f"  {name:23} {up(value)}")
    lines.append(f"  {'total including Mach':23} {up(heat['mach_and_adjusted'])}")
    state = result["state"]
    geom = state["geometry"]
    best = geom["alignment"]
    lines.extend(("", "Forward state estimates for feedback 1/8",
                  "The off-band estimate holds almost everywhere with",
                  "|x1 - (M-center)t| > |t| times the relative Mach radius.",
                  f"  gain L                  {up(state['gain'])}",
                  f"  refined jump J          {up(state['refined_jump'])}",
                  f"  off-band error          {up(state['off_band'])}",
                  f"  spacetime L^{state['order']} norm to power {state['order']}   "
                  f"{up(state['spacetime_moment'])}",
                  f"  each slice, same power  {up(state['each_slice_moment'])}"))
    if "joint" in result:
        lines.append(f"  guaranteed norm target  {drive._exact(result['target'])}")
    if "time" in geom:
        t = drive._exact(geom["time"])
        if geom["in_forward_box"]:
            lines.append(f"  t={t}, same power  {up(state['fixed_slice_moment'])}")
        else:
            lines.append(f"  t={t} outside [0,R], empty slice. No field estimate there.")
    if best["open_lower"]:
        lines.append("  Strengths at and below one are excluded.")
    lines.extend(("", "Side mismatch on the forward box for the radius interval",
                  f"  integrated volume       {up(geom['spacetime'])}",
                  f"  largest slice volume    {up(geom['each_slice'])}",
                  "The following strength optimizes integrated mismatch alone.",
                  f"  alternative strength    {drive._exact(best['strength'])}",
                  f"  optimal volume bound    {up(best['loss'])}"))
    return "\n".join(lines)


def _number(token):
    # Bound the decimal expansion before Fraction parses scientific notation.
    if len(token) > 2048:
        raise WorkLimit("input token exceeds 2048 characters")
    _, sep, exponent = token.strip().lower().partition("e")
    if sep and abs(int(exponent)) > 2048:
        raise WorkLimit("decimal exponent exceeds 2048 in magnitude")
    return Q(token)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("reading", help="downstream pressure plus k times shock heat density on the axial front at t=1")
    parser.add_argument("target", nargs="?", help="strict summed error goal for an exact reading")
    parser.add_argument("--trial", help="instead assess a supplied relative Mach strength > 1")
    parser.add_argument("--noise", help="absolute signal error bound for --trial (default 0)")
    parser.add_argument("--k", default="0", help="nonnegative heating coefficient (default 0)")
    parser.add_argument("--box", nargs=4, required=True, metavar=("B", "D", "R", "A"),
                        help="test value and derivative bounds, support radius, phase cap")
    parser.add_argument("--flow", nargs=5, default=("0",)*5, metavar=("M", "Y", "Z", "b", "a"),
                        help="lab Mach, transverse data and shear amplitudes (default all zero)")
    parser.add_argument("--n", type=int, default=0, help="exponential refinement index (default 0)")
    parser.add_argument("--order", type=int, default=2, help="state moment order (default 2)")
    parser.add_argument("--joint", action="store_true",
                        help="also meet the exact-reading target in both state norms")
    parser.add_argument("--at", help="add the state moment at a specified time")
    parser.add_argument("--readout-delta", nargs=3, default=("0",)*3, metavar=("S", "T", "P"),
                        help="signed changes in space, time and stopped readouts")
    parser.add_argument("--quadrature", nargs=8, default=("0",)*8, metavar="ETA",
                        help="independent absolute integration allowances, one per term")
    parser.add_argument("--max-steps", type=int, default=None, help="exact bisection limit (default 2048)")
    parser.add_argument("--json", action="store_true", help="write exact fractions as JSON strings")
    args = parser.parse_args([" "+s if len(s) > 1 and s[0] == "-" and s[1] in "0123456789."
                              else s for s in sys.argv[1:]])
    if (args.trial is None) == (args.target is None):
        parser.error("supply exactly one of the target or --trial")
    try:
        kw = {"flow": tuple(map(_number, args.flow)), "n": args.n, "order": args.order,
              "delta": tuple(map(_number, args.readout_delta)),
              "quadrature": tuple(map(_number, args.quadrature))}
        if args.at is not None:
            kw["at"] = _number(args.at)
        box = tuple(map(_number, args.box))
        k, d = _number(args.k), _number(args.reading)
        if args.trial is None:
            if args.noise is not None:
                parser.error("--noise requires --trial")
            if args.max_steps is not None:
                kw["max_steps"] = args.max_steps
            result = solve(k, d, _number(args.target), box, joint=args.joint, **kw)
        else:
            if args.joint:
                parser.error("--joint requires an exact reading and a target")
            if args.max_steps is not None:
                parser.error("--max-steps applies to exact bisection only")
            result = residual(k, d, _number(args.noise or "0"), _number(args.trial), box, **kw)
        print(json.dumps(result, default=drive._exact, indent=2) if args.json else report(result))
    except WorkLimit as exc:
        parser.exit(3, f"work limit reached, no certificate issued. {exc}\n")
    except (ValueError, ZeroDivisionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
