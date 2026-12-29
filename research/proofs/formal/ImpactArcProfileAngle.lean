import ImpactArcProfilePrimitive

/-! The half-angle reduction in the reciprocal integral is valid for every real
argument. Three exact reductions always land strictly in (-1/5,1/5). -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

def reduce (x : ℝ) : ℝ := x/(1 + Real.sqrt (1+x^2))

def reduced (x : ℝ) : ℝ := reduce (reduce (reduce x))

variable (x : ℝ)

theorem reduce_unit : |reduce x| < 1 := by
  have hp : (0:ℝ) < 1 + Real.sqrt (1+x^2) := by positivity
  rw [reduce,abs_div,abs_of_pos hp,div_lt_iff₀ hp,one_mul]
  have ht : |x| < Real.sqrt (1+x^2) :=
    (Real.lt_sqrt (abs_nonneg _)).mpr (by rw [sq_abs]; linarith)
  linarith

theorem reduce_eq : x * (1 - reduce x * reduce x) = reduce x + reduce x := by
  have hp : (0:ℝ) < 1 + Real.sqrt (1+x^2) := by positivity
  rw [reduce]
  field_simp
  linear_combination x * (1+Real.sqrt (1+x^2)) * Real.sq_sqrt (show 0 ≤ 1+x^2 by positivity)

theorem reduce_pos : 0 < 1 - reduce x * reduce x := by
  have hh := reduce_unit x
  nlinarith [abs_nonneg (reduce x),sq_abs (reduce x)]

theorem reduce_atan : Real.arctan x = 2 * Real.arctan (reduce x) := by
  rw [two_mul,Real.arctan_add (sub_pos.mp (reduce_pos x))]
  exact congrArg Real.arctan ((eq_div_iff (reduce_pos x).ne').mpr (reduce_eq x))

theorem reduced_atan : Real.arctan x = 8 * Real.arctan (reduced x) := by
  rw [reduce_atan x, reduce_atan (reduce x), reduce_atan (reduce (reduce x)),reduced]
  ring

theorem reduce_abs : |x| * (1 - |reduce x|^2) = 2 * |reduce x| := by
  have h := congrArg abs (reduce_eq x)
  rw [abs_mul,abs_of_pos (reduce_pos x),←two_mul,abs_mul,abs_of_pos
    (show (0:ℝ) < 2 by norm_num)] at h
  rw [sq_abs,pow_two]
  exact h

theorem shrink {a b : ℝ} (ha : |x| < a) (hb : 0 ≤ b) (hq : a*(1-b^2) ≤ 2*b) :
    |reduce x| < b := by
  have hp : 0 < 1-|reduce x|^2 := by rw [sq_abs,pow_two]; exact reduce_pos x
  have hx := mul_lt_mul_of_pos_right ha hp
  rw [reduce_abs] at hx
  by_contra! hc
  have he : b^2 ≤ |reduce x|^2 := by gcongr
  have ht : a*(1-|reduce x|^2) ≤ a*(1-b^2) :=
    mul_le_mul_of_nonneg_left (by linarith) ((abs_nonneg _).trans ha.le)
  linarith

theorem reduced_small : |reduced x| < 1/5 := by
  have h : |reduce (reduce x)| < 5/12 :=
    shrink _ (reduce_unit x) (by norm_num) (by norm_num)
  exact shrink _ h (by norm_num) (by norm_num)

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.reduce_unit
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.reduce_eq
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.reduce_pos
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.reduce_atan
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.reduced_atan
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.reduce_abs
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.shrink
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.reduced_small
