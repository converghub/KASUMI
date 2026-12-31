"""Sharp conditional prices from *all* observations at once.

Use signed dual vectors in original observation order. In an outer problem
each row may choose favorable coefficients. The smaller inner region works
for every set of coefficients, including the exact analytic functions.
A strict point is mandatory in either region. Its presence allows closed
optimizers to supply support limits even at unattained open faces.
"""

from fractions import Fraction as Q

from .impact_core import ONE, ZERO, Resolution
from .impact_interval import I, precision
from .impact_report import directed, interpretations
from .survey_cone import inequalities, observation_rows, separation
from .survey_grid import cut, factors
from .survey_inverse import EIGHT, LAYOUTS, schedule
from .survey_linear import UnboundedError, dot, feasible, optimize, permits

STRICT = (1, 1, 0, 1, 1)
# (occupancy of the LP mantissa, Python working bits, Lean factor precision).
# The kernels compute their own intervals and check inclusion before using
# the proposed LP coefficients. No equality of interval algorithms assumed.
LEVELS = ((192, 384, 640), (352, 576, 896), (608, 800, 1280), (848, 1024, 1664))


def _box(value, bits, absolute=False):
    """Enlarge by at least one dyadic spacing beyond each endpoint."""
    shift = bits
    if not absolute:
        top = max(abs(value.lo), abs(value.hi))
        if top:
            shift += top.denominator.bit_length() - top.numerator.bit_length()
    unit = Q(2) ** (-shift)
    return I((value.lo // unit - 1) * unit, (2 + value.hi // unit) * unit)


def _grid_row(T, d, bits):
    rate = factors(T, d)["net"] if d.j else -cut(I(T / d.n))
    # Only the single-sweep net may be arbitrarily close to cancellation.
    net = _box(rate, bits, absolute=d.j == 1)
    return (
        ZERO,
        net,
        I(Q(-1, 14 * d.m**2)),
        I(Q(1 - 3 * d.n, 28 * d.n * d.m**2)),
        ZERO,
    )


def _targets(T, d, bits):
    g = factors(T, d)
    m2 = d.m**2
    return (
        (ONE, ZERO, ZERO, ZERO, ZERO),
        (ZERO, ONE, ZERO, ZERO, ZERO),
        (ZERO, ZERO, I(Q(1, 7)), I(Q(2, 7)), ZERO),
        (ZERO, ZERO, ONE, ONE, ZERO),
        (ZERO, ZERO, ZERO, ZERO, ONE),
        (ZERO, ZERO, I(Q(-1, 14 * m2)), I(Q(-3, 28 * m2)), ZERO),
        (ZERO, _box(g["speed"], bits), ZERO, I(Q(1, 28 * m2 * d.n)), ZERO),
        (ZERO, _box(g["damping"], bits), ZERO, ZERO, ZERO),
    )


def _operators(T, d, mode, bits):
    grids = schedule(T, d, mode)
    thermal = observation_rows(T, d, "thermal")
    rows = tuple(
        thermal[i] if g is None else _grid_row(T, g, bits) for i, g in enumerate(grids)
    )
    goals = _targets(T, d, bits)
    indices = range(5 if mode == "stops" else 0, 8)
    bands = [
        (ZERO if g is None else row[1]) for g, row in zip(grids, rows, strict=True)
    ]
    return rows, {EIGHT[i]: goals[i] for i in indices}, bands


def _signed(v):
    return tuple(a - b for a, b in zip(v[::2], v[1::2], strict=True))


def _price(rows, samples, goal, solution):
    """Recheck compressed dual feasibility and exact complementary value."""
    primal, dual = solution
    w = _signed(dual)
    costs = tuple(
        sum((min(p * x.lo, p * x.hi) for p, x in zip(w, column, strict=True)), Q(0))
        for column in zip(*rows, strict=True)
    )
    cap = dot(w, (a.value for a in samples)) + dot(
        map(abs, w), (a.error for a in samples)
    )
    if any(a > b for a, b in zip(goal, costs, strict=True)) or dot(goal, primal) != cap:
        raise ArithmeticError("符号付きの重みと端点の値が一致しません。")
    return cap, primal, w


def _readout(l, r, floor):
    """Save the minimax centre with a cap valid for both numeric readings."""
    center = (l + r) / 2
    radius = (r - l) / 2
    value = float(center)
    bracket = interpretations(value)
    allowance = directed(max(bracket.hi - l, r - bracket.lo), True)
    exact = interpretations(allowance).lo
    if radius < 0 or bracket.hi - l > exact or r - bracket.lo > exact:
        raise ArithmeticError("出力値の誤差限界を確認できません。")
    reported = None if floor is None else directed(floor, False)
    if floor is not None and not 0 <= interpretations(reported).hi <= floor <= radius:
        raise ArithmeticError("最小誤差の下界と上界が矛盾しています。")
    return {
        "value": value,
        "decimal": str(value),
        "radius": allowance,
        "lower": reported,
        "bounds": [directed(l, False), directed(r, True)],
        "optimal": floor is not None and floor == radius,
    }


def _prices(rows, samples, goals, A, b, inner):
    lower = tuple(tuple(x.lo for x in a) for a in goals.values())
    upper = tuple(tuple(x.hi for x in a) for a in goals.values())

    def minus(z):
        return tuple(-v for v in z)

    objectives = tuple(
        z for lo, hi in zip(lower, upper, strict=True) for z in (minus(lo), hi)
    )

    def endpoints(matrix, directions):
        points = optimize(matrix, b, directions)
        if len(points) != len(directions) or not all(
            permits(x, matrix, b, (False,) * len(STRICT)) for x, _ in points
        ):
            raise ArithmeticError("端点が測定制約を満たしません。")
        return points

    outer = endpoints(A, objectives)
    pins = None
    if inner is not None:
        adverse = tuple(
            z for lo, hi in zip(lower, upper, strict=True) for z in (minus(hi), lo)
        )
        pins = endpoints(inner, adverse)
    exact, display = {}, {}
    for i, (name, row) in enumerate(goals.items()):
        j = 2 * i
        L, left, debit = _price(rows, samples, objectives[j], outer[j])
        U, right, credit = _price(rows, samples, objectives[j + 1], outer[j + 1])
        out = {
            "left": left,
            "right": right,
            "debit": debit,
            "credit": credit,
            "low": -L,
            "high": U,
            "band": row[1] if name in ("time", "iteration") else ZERO,
        }
        floor = None
        if pins is not None:
            a, c = pins[j][0], pins[j + 1][0]
            floor = max(Q(0), (dot(lower[i], c) - dot(upper[i], a)) / 2)
            out.update(inner_left=a, inner_right=c, floor=floor)
        display[name] = _readout(-L, U, floor)
        exact[name] = out
    return exact, display


def _attempt(T, d, mode, samples, bits, lean_bits, final):
    rows, goals, bands = _operators(T, d, mode, bits)
    A, b = inequalities(rows, samples, False)
    point, negative = feasible(A, b, STRICT)
    proof = {"bands": bands, "lean_bits": lean_bits}
    if point is None:
        w = _signed(negative)
        if not separation(rows, samples, STRICT, w):
            raise ArithmeticError("観測の非整合を再検査できません。")
        proof["weights"] = w
        return "excluded", {}, proof

    inner, _ = inequalities(rows, samples, True)
    anchor = point
    if not permits(anchor, inner, b, STRICT):
        anchor, _ = feasible(inner, b, STRICT)
    if anchor is None and not final:
        return None
    kind = "compatible" if anchor is not None else "undetermined"
    proof["point"] = anchor if anchor is not None else point
    proof["rates"], public = _prices(
        rows, samples, goals, A, b, inner if anchor is not None else None
    )
    return kind, public, proof


def solve(T, d, mode, data):
    """Use a common latent vector even for the three discrepancy-only runs."""
    samples = tuple(data[k] for k in LAYOUTS[mode])
    for level in LEVELS:
        bits, work, p = level
        with precision(work):
            try:
                answer = _attempt(T, d, mode, samples, bits, p, level == LEVELS[-1])
            except (UnboundedError, Resolution, ZeroDivisionError):
                if level == LEVELS[-1]:
                    raise
                continue
        if answer is not None:
            kind, display, proof = answer
            return {"kind": kind, "bits": bits, "estimates": display}, proof
    raise ArithmeticError("同時復元の精度が不足しています。")
