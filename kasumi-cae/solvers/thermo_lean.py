"""Serialize a checked thermodynamic experiment as an ordinary Lean module.

Inputs that reach the emitted source are integer literals, booleans, and
a hexadecimal digest. The result does not depend on external evaluators.
"""

import hashlib
import json
from dataclasses import astuple
from fractions import Fraction as Q
from math import gcd, lcm

from .thermo_bounds import Bound
from .thermo_capped import Capped, Obstruction
from .thermo_case import Experiment, Measured, Proof, check
from .thermo_surd import Surd, basis, rate_bracket


def _tuple(*args):
    return "⟨" + ", ".join(map(str, args)) + "⟩"


def _fin(i):
    return _tuple(i, "by decide +kernel")


def _int(x, d):
    if d % x.denominator:
        raise ArithmeticError("証明書の分母が一致しません。")
    return x.numerator * (d // x.denominator)


def _witness(b, d):
    w = b.weights + ((b.weights[-1][0], Q(0)),) * (3 - len(b.weights))
    den = lcm(*(x.denominator for i, x in w))
    sites = "![" + ", ".join(_fin(i) for i, x in w) + "]"
    mass = "![" + ", ".join(str(_int(x, den)) for i, x in w) + "]"
    return _tuple(
        *(_int(x, d) for x in (b.lower, b.upper, b.price, b.thermal)),
        _fin(b.tangent),
        sites,
        den,
        mass,
    )


def _pad(weights):
    # Positive multipliers only. Split the last one into identical pieces.
    i, w = weights[-1]
    n = 4 - len(weights)
    return weights[:-1] + ((i, w / n),) * n


def _side(i, n, pair=False):
    axis = n * n if pair else 2 * n
    if i >= axis:
        return ".inr " + ("false" if i == axis else "true")
    a, b = divmod(i, n if pair else 2)
    return (
        ".inl ("
        + _fin(a)
        + ", "
        + (_fin(b) if pair else ("true" if b else "false"))
        + ")"
    )


def _endpoint(end, n):
    w = _pad(end.weights)
    raw = [end.energy, end.pressure, end.temperature, *(x for _, x in w)]
    d = next((basis(x) for x in raw if x.b), 0)
    vals = [x.coefficients(d) for x in raw]
    den = lcm(*(x.denominator for pair in vals for x in pair))
    pairs = [_tuple(_int(a, den), _int(b, den)) for a, b in vals]
    return _tuple(d, den, *pairs[:3], *(_side(i, n) for i, _ in w), *pairs[3:])


def _obstruction(proof, n):
    w = _pad(proof.weights)
    den = lcm(*(x.denominator for i, x in w))
    mass = [_int(x, den) for i, x in w]
    factor = gcd(*mass)
    return _tuple(*(_side(i, n, True) for i, _ in w), *(x // factor for x in mass))


def _separate(a, b):
    # Even different quadratic fields can be compared to a shared rational.
    for precision in (0, 4, 12, 32, 80, 200, 500, 1000):
        x, y = a.bracket(precision)[1], b.bracket(precision)[0]
        if x < y:
            return (x + y) / 2
    raise ArithmeticError("端点を分離する有理数を1000桁以内で構成できません。")


def _grid(x, digits):
    return _tuple(*(_int(q, 10**digits) for q in x.bracket(digits)))


def _rates(c, bounds):
    return [
        _tuple(
            *(
                _int(q, 10**c.digits)
                for q in rate_bracket(c.b.energy - x, c.mass_squared, c.digits)
            )
        )
        for x in reversed(bounds)
    ]


def _other_grids(c, bounds, lo, hi, radical):
    d = c.digits
    grid = _tuple(
        _grid(Surd(0, 1, c.mass_squared), d),
        *(_grid(x, d) for x in bounds),
        *(_grid(x - c.a.energy, d) for x in bounds),
        *_rates(c, bounds),
    )
    args = "(D := D) (data := data) (l := l) (r := r)"

    def bracket(call, k):
        return call + f" (e := scale) (g := outputs.{k}) (by decide +kernel)"

    def energy(key, k):
        if radical:
            return bracket(
                f"locates_sound (d := {key}.d) (x := {key}.u) (D := {key}.E)", k
            )
        return bracket(f"rational_energy (D := D) (v := {key})", k)

    def work(key, k):
        if radical:
            return bracket(f"surd_work (D := D) (v := (data.get l).U) (w := {key})", k)
        return bracket(f"simple_grid (D := D) (v := {key}) (u := (data.get l).U)", k)

    def rate(key, k):
        if radical:
            return bracket(f"surd_rate {args} (w := {key})", k)
        return bracket(f"simple_rate {args} (u := {key})", k) + " (by decide +kernel)"

    mass = bracket(f"mass_grid {args}", "mass") + " (by decide +kernel)"
    terms = [
        mass,
        energy(lo, "energyLow"),
        energy(hi, "energyHigh"),
        work(lo, "workLow"),
        work(hi, "workHigh"),
        rate(hi, "rateLow"),
        rate(lo, "rateHigh"),
    ]
    return grid, "⟨" + ",\n   ".join(terms) + "⟩"


def module(c: Experiment, proof: Proof) -> str:
    bounds = check(c, proof)
    digest = hashlib.sha256(
        (c.csv() + json.dumps(c.options(), sort_keys=True)).encode()
    ).hexdigest()
    name = "Kasumi.Impact.Envelope.Case" + digest[:20]
    n = len(c.data)
    d = c.denominator()
    if type(proof) is Bound:
        d = lcm(
            d,
            *(
                x.denominator
                for x in (proof.lower, proof.upper, proof.price, proof.thermal)
            ),
        )
    p, q = (_int(x, d) for x in c.floor)
    rows = ",\n  ".join(_tuple(*(_int(x, d) for x in astuple(row))) for row in c.data)
    lines = [
        f"""import ImpactReceiptQuantize

/-! Generated by kasumi-cae. The columns are τ, s, U, P, T in units of 1/D.
Indices start at zero. The optional t, p and q use the same denominator. -/
noncomputable section
namespace {name}
open Receipt

set_option maxRecDepth 16384
set_option maxHeartbeats {max(2400000, 5000 * n * n)}

def D : ℤ := {d}
def p : ℤ := {p}
def q : ℤ := {q}
def data : List Receipt.Row := [
  {rows}]
def l : Fin data.length := {_fin(c.left)}
def r : Fin data.length := {_fin(c.right)}
def A := table D data
"""
    ]
    names = []

    def theorem(label, statement, body):
        lines.append(f"theorem {label} {statement} :=\n  {body}\n")
        names.append(label)

    if c.t is None:
        lines.append(
            "def eligible := AboveFloor (target A l r) (value D p) (value D q)\n"
        )
        test = "checkTable D data"
    else:
        lines.append(
            f"def t : ℤ := {_int(c.t, d)}\ndef eligible := Quadratic.screened (value D t) (target A l r) (value D p) (value D q)\n"
        )
        test = "CappedCheck.check D t data"
    theorem("fits", f": {test} = true", "by decide +kernel")
    theorem(
        "shock",
        ": Compressive A l r",
        "compressive (d := D) (rows := data) (l := l) (r := r) (by decide +kernel)",
    )
    ix = "(rows := data) (l := l) (r := r)"
    sx = "(D := D) (t := t) (p := p) (q := q) (data := data) (l := l) (r := r)"
    if type(proof) is Measured:
        lines.append(f"def measuredIndex : Fin data.length := {_fin(proof.index)}\n")
        proc = (
            ("floor_seen" if bounds else "floor_reject")
            if c.t is None
            else ("capped_seen" if bounds else "reject_seen")
        )
        args = f"(d := D) (p := p) (q := q) {ix} (i := measuredIndex)"
        if c.t is not None:
            args += " (t := t)"
        answer = (
            f"{proc} {args}\n    (by decide +kernel)"
            + (" fits" if bounds else "")
            + " (by decide +kernel) (by decide +kernel)"
        )
        L = H = "(A measuredIndex).U"
        lo = hi = "(data.get measuredIndex).U"
    elif type(proof) is Bound:
        lines.append(
            f"def w : Receipt.Witness data.length :=\n  {_witness(proof, d)}\n"
        )
        theorem(
            "dual",
            ": FloorTicket A (A r).τ (A l).s (value D p) (value D q) (value D w.L) (value D w.H) (ticket D w)",
            f"floor_checked (d := D) (p := p) (q := q) {ix} (b := w)\n    (valid fits) (by decide +kernel)",
        )
        direction = "floor_range" if bounds else "floor_empty"
        comparison = "value_lt" if bounds else "value_le"
        answer = f"{direction} (l := l) (r := r) dual ({comparison} (d := D) (by decide +kernel) (by decide +kernel))"
        L, H = "(value D w.L)", "(value D w.H)"
        lo, hi = "w.L", "w.H"
    elif type(proof) is Obstruction:
        lines.append(
            f"def w : Surd.Obstruction data.length :=\n  {_obstruction(proof, n)}\n"
        )
        answer = (
            f"Surd.rejects {sx} (w := w)\n    (by decide +kernel) (by decide +kernel)"
        )
    else:
        lines.append(
            f"def lo : Surd.Witness data.length :=\n  {_endpoint(proof.lower, n)}\n"
            f"def hi : Surd.Witness data.length :=\n  {_endpoint(proof.upper, n)}\n"
        )
        mid = _separate(*bounds)
        answer = f"""Surd.certified {sx}
    (a := lo) (b := hi) (m := {mid.numerator}) (e := {mid.denominator})
    fits (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)"""
        L, H = "(Surd.energy lo)", "(Surd.energy hi)"
        lo, hi = "lo", "hi"
    if bounds is None:
        theorem("incompatible", ": ¬ ∃ F, eligible F ∧ Reads A F", answer)
    else:
        theorem("exactWindow", f": Range A l r eligible {L} {H}", answer)
        lines.append(f"""def scale : ℤ := {10**c.digits}
def low : Grid := {_grid(c.b.energy - bounds[1], c.digits)}
def high : Grid := {_grid(c.b.energy - bounds[0], c.digits)}
""")
        test = "surd_grid" if type(proof) is Capped else "simple_grid"
        arg = "w" if type(proof) is Capped else "u"

        def rounded(key, v):
            return f"{test} (D := D) (v := (data.get r).U) ({arg} := {v}) (e := scale) (g := {key}) (by decide +kernel)"

        theorem(
            "report",
            f": Report A l r eligible {L} {H} scale low high",
            f"⟨shock,exactWindow,\n   {rounded('low', hi)},\n   {rounded('high', lo)}⟩",
        )
        extras, rounding = _other_grids(c, bounds, lo, hi, type(proof) is Capped)
        lines.append(f"def outputs : Outputs :=\n  {extras}\n")
        theorem("allGrids", f": Located A l r {L} {H} scale outputs", rounding)
        theorem(
            "heat",
            f"""(v : ℝ) :
    (∃ F, eligible F ∧ Reads A F ∧ dissipation A l r F = v) ↔
      v ∈ spread ((A r).U - {H}) ((A r).U - {L})""",
            "heat_values exactWindow v",
        )
        theorem(
            "work",
            f"""(v : ℝ) :
    (∃ F, eligible F ∧ Reads A F ∧ stored A l r F = v) ↔
      v ∈ spread ({L} - (A l).U) ({H} - (A l).U)""",
            "stored_values exactWindow v",
        )
        theorem(
            "heatRate",
            f"""(v : ℝ) :
    (∃ F, eligible F ∧ Reads A F ∧ flux A l r * dissipation A l r F = v) ↔
      v ∈ spread (flux A l r * ((A r).U - {H})) (flux A l r * ((A r).U - {L}))""",
            "heat_rate_values exactWindow shock v",
        )
        theorem(
            "optimal",
            """(i j : ℤ) :
    Receipt.Covers A l r eligible (value scale i) (value scale j) ↔
      i ≤ low.left ∧ high.right ≤ j""",
            "smallest report i j",
        )
        theorem(
            "gridHeat",
            """:
    GridOptimum (fun v => ∃ F, eligible F ∧ Reads A F ∧ dissipation A l r F = v)
      scale low high""",
            "round_heat report",
        )
        theorem(
            "gridRate",
            """:
    GridOptimum (fun v => ∃ F, eligible F ∧ Reads A F ∧ flux A l r * dissipation A l r F = v)
      scale outputs.rateLow outputs.rateHigh""",
            "round_rate report allGrids",
        )
    lines.append("end " + name)
    lines.append("\n".join(f"#print axioms {name}.{label}" for label in names) + "\n")
    return "\n".join(lines)
