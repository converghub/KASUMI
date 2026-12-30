import ImpactGridBoxBudget

/-!
Relative control of the rising exponential avoids the factor exp(200). A single
amplification function accounts for the small denominators at short elapsed times.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

def amplification (t : ℚ) := 1 + 1/(2*t)

theorem amplification_one (ht : 0 < T) : 1 ≤ amplification T :=
  le_add_of_nonneg_right (by positivity)

theorem amplification_pos (ht : 0 < T) : 0 < amplification T :=
  zero_lt_one.trans_le (amplification_one ht)

theorem amplification_release (p : ℕ) (ht : 0 < T) :
    1 ≤ amplification T * (released p T).lo := by
  have h := amplification_pos ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left (2*T/(1+2*T)) _) h.le)
  apply le_of_eq
  unfold amplification
  field_simp
  ring

theorem exp_control {q : ℚ} (hp : 32 ≤ p) (hq : |q| ≤ 200) :
    width (expAt p q) ≤ roundoff p * (expAt p q).lo :=
  (expAt_relative_width hq (warmed hp)).trans
    (mul_le_mul_of_nonneg_right (exp_le_roundoff p) (expAt_pos p hq).le)

theorem release_control (hp : 32 ≤ p) (ht : 0 < T) (hu : T ≤ 100) :
    width (released p T) ≤ roundoff p := by
  have hx : (expAt p (-2*T)).lo ≤ 1 := by
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [Rat.cast_one]
    refine (decay_holds p ht hu).1.trans ?_
    have h : (0:ℝ) < T := Rat.cast_pos.mpr ht
    exact Real.exp_le_one_iff.mpr (by linarith)
  rw [released]
  refine le_trans (narrow _ _ _) ?_
  rw [width_sub,point_width,zero_add]
  exact scaled_width (roundoff_pos p).le
    (exp_control hp (by rw [neg_mul,abs_neg]; exact exp_arg ht hu)) hx

theorem shifted_control (hp : 32 ≤ p) (ht : 0 < T) (hu : T ≤ 100) :
    width (shifted p T) ≤ amplification T * roundoff p * (shifted p T).lo := by
  let Z := shifted p T
  let E := expAt p (2*T)
  have hz : 2*T ≤ Z.lo := (le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right ht.le)).trans (le_max_left _ _)
  have ha : 1 ≤ 1/(2*T)*Z.lo := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),one_mul]
    exact hz
  have he : E.lo-1 ≤ Z.lo := le_max_right _ _
  have hc : E.lo ≤ amplification T * Z.lo := by
    unfold amplification
    linarith only [ha,he]
  have hw : width Z ≤ width E := by
    change E.hi-1-Z.lo ≤ E.hi-E.lo
    linarith only [he]
  rw [mul_right_comm]
  exact hw.trans ((exp_control hp (exp_arg ht hu)).trans
    (by rw [mul_comm (roundoff p) E.lo]; exact mul_le_mul_of_nonneg_right hc (roundoff_pos p).le))

theorem cut_control (hp : 32 ≤ p) (ht : 0 < T) (hu : T ≤ 100) (d : Grid) :
    width (gridCut p T d ht) ≤ amplification (step T d) * roundoff p := by
  have h := step_pos ht d
  have hz := ordered (shifted_holds p h (step_max ht hu d))
  have he := shifted_pos p h
  have hx := (by positivity : 0 ≤ 2*step T d)
  have hb := point_div_width he hz hx (shifted_control hp h (step_max ht hu d))
  have hr := mul_nonneg (amplification_pos h).le (roundoff_pos p).le
  refine scaled_width hr ?_ ((ordered (gridCut_holds p ht hu d)).trans (gridCut_max p ht d))
  rw [gridCut,cutAt,div_ends (A:=point (2*step T d)) hx he le_rfl hz]
  exact le_trans (narrow _ _ _) (le_trans hb (mul_le_mul_of_nonneg_left (le_max_right _ _) hr))

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.amplification_one
#print axioms Kasumi.Impact.Port.GridBox.amplification_pos
#print axioms Kasumi.Impact.Port.GridBox.amplification_release
#print axioms Kasumi.Impact.Port.GridBox.exp_control
#print axioms Kasumi.Impact.Port.GridBox.release_control
#print axioms Kasumi.Impact.Port.GridBox.shifted_control
#print axioms Kasumi.Impact.Port.GridBox.cut_control
