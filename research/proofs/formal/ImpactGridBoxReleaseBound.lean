import ImpactGridBoxOperating

/-!
Subtracting the unit state costs at most a factor proportional to the inverse time
step. Bounding the relative width beforehand avoids an exponential constant for the
cut.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

variable (r : Operating p T d)
include r

theorem release_relative :
    width (released p T) ≤ 1/10^146 * (released p T).lo := by
  have hx : (expAt p (-2*T)).lo ≤ 1 := by
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [Rat.cast_one]
    refine (decay_holds p (duration_pos r) r.upper).1.trans ?_
    have h : (0:ℝ) < T := Rat.cast_pos.mpr (duration_pos r)
    exact Real.exp_le_one_iff.mpr (by linarith)
  rw [released]
  refine le_trans (narrow _ _ _) ?_
  rw [width_sub,point_width,zero_add]
  have hc := scaled_width (by norm_num : (0:ℚ) ≤ 2/10^163)
    (exp_relative r (minus_arg r)) hx
  exact hc.trans ((by decide +kernel : (2:ℚ)/10^163 ≤ 1/10^146*(1/10^15)).trans
    (mul_le_mul_of_nonneg_left (release_min r) (by norm_num)))

theorem shifted_relative :
    width (shifted p (step T d)) ≤ 1/10^142 * (shifted p (step T d)).lo := by
  let h := step T d
  let E := expAt p (2*h)
  let Z := shifted p h
  have hh := step_pos (duration_pos r) d
  have h₁ : 1/10^20 ≤ Z.lo := by
    refine le_trans (step_min r) (le_trans ?_ (le_max_left (2*h*(1+h)) _))
    unfold h
    nlinarith only [hh,sq_nonneg (step T d)]
  have h₂ : E.lo-1 ≤ Z.lo := le_max_right _ _
  have h₃ : width Z ≤ width E := by
    unfold width
    change E.hi-1-Z.lo ≤ _
    linarith only [h₂]
  have h₄ : width E ≤ 2/10^163 * E.lo :=
    exp_relative r (exp_arg hh (step_max (duration_pos r) r.upper d))
  change width Z ≤ 1/10^142 * Z.lo
  linarith only [h₁,h₂,h₃,h₄]

theorem cut_relative :
    width (gridCut p T d (duration_pos r)) ≤ 1/10^142 * (gridCut p T d (duration_pos r)).lo := by
  have ht := duration_pos r
  have h := step_pos ht d
  have hz := ordered (shifted_holds p h (step_max ht r.upper d))
  have he := shifted_pos p h
  have hx := (by positivity : 0 ≤ 2*step T d)
  have hb := point_div_width he hz hx (shifted_relative r)
  rw [gridCut,cutAt,div_ends (A:=point (2*step T d)) hx he le_rfl hz]
  exact le_trans (narrow _ _ _) (le_trans hb
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))

theorem cut_absolute : width (gridCut p T d (duration_pos r)) ≤ 1/10^142 :=
  scaled_width (by norm_num) (cut_relative r)
    ((ordered (gridCut_holds p (duration_pos r) r.upper d)).trans
      (gridCut_max p (duration_pos r) d))

theorem release_absolute : width (released p T) ≤ 1/10^146 := by
  obtain ⟨_,ha,hb⟩ := release_witness p (duration_pos r) r.upper
  exact scaled_width (by norm_num) (release_relative r) (hb.trans ha)

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.release_relative
#print axioms Kasumi.Impact.Port.GridBox.shifted_relative
#print axioms Kasumi.Impact.Port.GridBox.cut_relative
#print axioms Kasumi.Impact.Port.GridBox.cut_absolute
#print axioms Kasumi.Impact.Port.GridBox.release_absolute
