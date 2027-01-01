"""Validate a solvers.material report and generate a Lean arithmetic certificate."""

import json
import sys
from fractions import Fraction
from inspect import signature

from .material import analyze


def _object(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("JSON のキーが重複しています。")
    return obj


def _same(actual, expected):
    """Ordinary dictionary equality treats 0 and False as interchangeable."""
    if type(actual) is not type(expected):
        return False
    if type(expected) is dict:
        return (
            all(type(key) is str for key in actual)
            and actual.keys() == expected.keys()
            and all(_same(actual[key], value) for key, value in expected.items())
        )
    if type(expected) is list:
        return len(actual) == len(expected) and all(
            _same(x, y) for x, y in zip(actual, expected, strict=True)
        )
    return actual == expected


def module(report):
    """Check the entire object, including values that do not appear in Lean.

    For a ≤ 2b the two distinct wells are absent. Omit their null quantities.
    """
    if type(report) is not dict or type(report.get("input")) is not dict:
        raise ValueError("解析結果と input は JSON オブジェクトで指定してください。")
    data = report["input"]
    if data.keys() != signature(analyze).parameters.keys() or not all(
        type(key) is str and type(value) is str for key, value in data.items()
    ):
        raise ValueError("材料の入力項目または型が正しくありません。")
    expected = analyze(**data)
    if not _same(report, expected):
        raise ValueError("材料を再計算した値、型または分数の標準表記と一致しません。")

    # Use the solver's declaration order and only trusted keys. No user-provided
    # text is interpolated in the generated module.
    fields = expected["input"].copy()
    benchmark = expected["benchmark"]
    for group, keys in (
        (
            expected["material"],
            (
                "minimum",
                "well_squared",
                "fluid_pressure",
                "normal_difference",
                "quartic_difference",
            ),
        ),
        (benchmark["tent"], ("position_error", "gradient_error")),
        (benchmark["probe"], ("plus", "minus", "noise_threshold")),
        (benchmark["pulse"], ("centre_speed", "integrated_force_bound", "ratio_lower")),
    ):
        fields.update((key, group[key]) for key in keys if group[key] is not None)
    fields["pulse_pressure"] = benchmark["pulse"]["fluid_pressure"]
    for key, value in benchmark["observations"].items():
        if key not in ("solid_cauchy_diagonal", "fluid_pressure"):
            fields[key] = value
    declarations = "\n".join(
        f"def {key} : ℝ := {Fraction(value)}" for key, value in fields.items()
    )
    if "well_squared" in fields:
        branch = """2*lateral < axial ∧ well_squared = (axial^2-4*lateral^2)/2 ∧
    fluid_pressure = matchPressure axial lateral stiffness pressure"""
        branch_defs = ", well_squared, fluid_pressure, matchPressure"
    else:
        branch = "axial ≤ 2*lateral"
        branch_defs = ""
    return f"""import material_transition
import material_identify
import material_loss
import material_compatible

noncomputable section
namespace Kasumi.FreeBoundary.Material.Record

{declarations}

theorem checked_material :
    0 < lateral ∧ lateral ≤ axial ∧ 0 < stiffness ∧ 0 < pressure ∧
    0 < step ∧ 0 < probe ∧ 0 ≤ noise ∧ 1 ≤ frequency ∧
    minimum = axialMinimum stiffness axial lateral ∧
    normal_difference = 4*stiffness*probe^2/3 ∧
    quartic_difference = 2*stiffness*probe^2/3 ∧
    {branch} := by
  norm_num [axial, lateral, stiffness, pressure, step, probe, noise, frequency,
    minimum, axialMinimum, normal_difference, quartic_difference{branch_defs}]

end Kasumi.FreeBoundary.Material.Record
end
#print axioms Kasumi.FreeBoundary.Material.Record.checked_material
"""


if __name__ == "__main__":
    try:
        print(module(json.load(sys.stdin, object_pairs_hook=_object)), end="")
    except (ValueError, RecursionError) as exc:
        sys.exit(f"材料の解析結果を読み込めませんでした。{exc}")
