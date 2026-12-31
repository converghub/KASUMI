"""Emit domain-specific claims. Lean independently checks all reported endpoints."""

from fractions import Fraction as Q
from hashlib import sha256

from .cubic_flux import inverse


def _literal(x):
    value = Q(x)
    if value.denominator == 1:
        return str(value.numerator)
    return f"({value.numerator} / {value.denominator})"


def _numbers(*xs):
    return ", ".join(map(_literal, xs))


def module(result):
    s = result["input"]
    g = Q(s["gamma"])
    b = Q(result["baseline"])
    n = s["terms"]
    heat = s["heat"]
    level = result["compatibility"]
    args = _numbers(g, s["rho"], s["drop"], b)
    if s["mach"] is not None:
        state = result["state"]
        witness = "." + level
        if heat is not None:
            witness += " (" + _literal(heat) + ")"
        data = _numbers(
            s["mach"],
            state["w"],
            state["compression"],
            state["pressure_rise"],
            state["effective_pressure"],
            *result["correction"],
            *result["heat"],
        )
        fields = f"{data}, {n}, {str(result['exact']).lower()}, {witness}"
        name = "Fixed"
    else:
        if heat is None:
            witness = ".unchecked"
        elif level == "excluded":
            witness = ".excluded (" + _literal(heat) + ")"
        else:
            ratio = Q(heat) / b
            lo, hi = inverse(g, ratio, n)
            left, right = inverse(g, ratio, 0)
            nl = 0 if left == lo else n
            nr = 0 if right == hi else n
            data = _numbers(lo, hi, *result["inverse_w"], *result["inverse_mach"])
            witness = f".compatible ({_literal(heat)}) ⟨{data}, {nl}, {nr}⟩"
        risk = result["minimax"]
        data = _numbers(*result["heat"], risk["estimate"], risk["abs_error"])
        fields = f"{data}, {witness}"
        name = "Free"
    key = sha256(f"{name} {args} {fields}".encode()).hexdigest()[:24]
    return f"""import ImpactFluxExport

-- Read the exact rational data and replay with the KASUMI formal library.
namespace Kasumi.Impact.CubicFlux.Record.R{key}
open Certificate

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def source : Source := ⟨{args}⟩
def report : {name} := ⟨{fields}⟩

theorem verified : report.Sound source :=
  report.certify source (by decide +kernel)

end Kasumi.Impact.CubicFlux.Record.R{key}
#print axioms Kasumi.Impact.CubicFlux.Record.R{key}.verified
"""
