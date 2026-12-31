import ImpactLensExactSearch

/-! An exact rational decision at the cubical threshold. The sign test is justified on the full positive half-line, so the bisection search never needs to reject by a depth cutoff. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface


theorem distinct_root {z : ℝ} (hz : 0 < z) :
    z < cutLow+cutHigh ↔ z^3-5 < 3*cutLow*cutHigh*z := by
  have h₁ := cut_intervals.1.1
  have h₂ := zero_lt_one.trans cut_intervals.2.1
  let v := cutLow+cutHigh
  have hp : 0 < z^2+z*v+v^2-3*cutLow*cutHigh := by
    unfold v
    nlinarith [sq_nonneg (cutLow-cutHigh),mul_pos h₁ h₂,mul_pos hz h₁,mul_pos hz h₂]
  have he : (z-v)*(z^2+z*v+v^2-3*cutLow*cutHigh) = z^3-5-3*cutLow*cutHigh*z := by
    unfold v
    linear_combination -cut_low_cube - cut_high_cube
  rw [←sub_neg (a:=z^3-5),←he,mul_neg_iff]
  simp [hp,not_lt.mpr hp.le,v]

theorem algebraic {z : ℝ} (hz : 0 < z) :
    z < cutLow+cutHigh ↔ 4*(z^3-5)^3 < 243*z^3 := by
  have hm : StrictMono (fun x : ℝ => x^3) := (show Odd 3 from by decide).strictMono_pow
  have hv : (3*cutLow*cutHigh*z)^3 = 243*z^3/4 := by
    rw [mul_pow,mul_pow,mul_pow,cut_low_cube,cut_high_cube]
    ring
  rw [distinct_root hz,←hm.lt_iff_lt]
  change (z^3-5)^3 < (3*cutLow*cutHigh*z)^3 ↔ _
  rw [hv,lt_div_iff₀' (by norm_num : (0:ℝ) < 4)]

def accepted (p : ℚ) :=
  let z := 2+2/(p+2)
  0 < p ∧ 4*(z^3-5)^3 < 243*z^3

instance (p : ℚ) : Decidable (accepted p) := by unfold accepted; infer_instance

theorem permission (p : ℚ) : accepted p ↔ 2/contrast-2 < (p:ℝ) := by
  have hc := contrast_range.1
  have hl : 0 < 2/contrast-2 := by
    rw [sub_pos,lt_div_iff₀ hc]
    linarith [contrast_range.2]
  by_cases hp : 0 < p
  · have h' : 0 < (p:ℝ) := by exact_mod_cast hp
    have hv : 0 < (p:ℝ)+2 := by positivity
    have hz : 0 < 2+2/((p:ℝ)+2) := by positivity
    simp only [accepted,and_iff_right hp]
    rw [←Rat.cast_lt (K:=ℝ)]
    push_cast
    rw [←algebraic hz,←lt_sub_iff_add_lt',sub_lt_iff_lt_add,
      div_lt_iff₀ hv,div_lt_iff₀ hc,mul_comm ((p:ℝ)+2)]
    rfl
  have h' : (p:ℝ) ≤ 0 := by exact_mod_cast (le_of_not_gt hp)
  simp [accepted,hp,not_lt.mpr (h'.trans hl.le)]

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.distinct_root
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.algebraic
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.permission
