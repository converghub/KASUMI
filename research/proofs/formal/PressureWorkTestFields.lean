import PressureWorkLower

/-! One-sided residual shrinkage preserves a lower bound for arbitrary sign groups. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical

def trim (t r : ℝ) := if 0 ≤ r then max 0 (r-t) else -max 0 (-r-t)

theorem trim_ok {r v t : ℝ} (he : |r-v| ≤ t) :
    max 0 (|r|-t)^2 ≤ 2*trim t r*v-(trim t r)^2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp he
  unfold trim
  split_ifs with hp
  · rw [abs_of_nonneg hp]
    rcases le_total (r-t) 0 with h|h
    · rw [max_eq_left h]; norm_num
    rw [max_eq_right h]
    nlinarith only [mul_le_mul_of_nonneg_right (show r-t ≤ v by linarith) h]
  rw [abs_of_neg (lt_of_not_ge hp)]
  rcases le_total (-r-t) 0 with h|h
  · rw [max_eq_left h]; norm_num
  rw [max_eq_right h]
  nlinarith only [mul_le_mul_of_nonneg_right (show -r-t ≤ -v by linarith) h]

theorem trim_improves (r t : ℝ) :
    r^2-2*t*|r| ≤ max 0 (|r|-t)^2 := by
  rcases le_total (|r|-t) 0 with h|h
  · rw [max_eq_left h]
    nlinarith only [sq_abs r,mul_nonpos_of_nonpos_of_nonneg h (abs_nonneg r),sq_nonneg r]
  rw [max_eq_right h]
  nlinarith only [sq_abs r,sq_nonneg t]
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)

def slice (c : Finset V) (x : Vec V) : Vec V := fun i => if i ∈ c then x i else 0
def positiveGroup (x : Vec V) := univ.filter (fun i => 0 ≤ x i)
def negativeGroup (x : Vec V) := univ.filter (fun i => x i < 0)

omit [Fintype V] [Fintype E] in
theorem independent_field (c : Finset V) (hc : Independent g c) (x : Vec V) :
    Coherent g (slice c x) := by
  apply color_coherent g hc
  exact fun i hi => if_neg hi

omit [Fintype E] in
theorem positive_field (x : Vec V) (t : ℝ) :
    Coherent g (slice (positiveGroup x) (fun i => trim t (x i))) := by
  have hp (i : V) : 0 ≤ slice (positiveGroup x) (fun j => trim t (x j)) i := by
    rw [slice]
    split_ifs with h
    · rw [trim,if_pos ((mem_filter.mp h).2 : 0 ≤ x i)]
      exact le_max_left ..
    exact le_rfl
  exact fun _ => mul_nonneg (hp _) (hp _)

omit [Fintype E] in
theorem negative_field (x : Vec V) (t : ℝ) :
    Coherent g (slice (negativeGroup x) (fun i => trim t (x i))) := by
  have hp (i : V) : slice (negativeGroup x) (fun j => trim t (x j)) i ≤ 0 := by
    rw [slice]
    split_ifs with h
    · rw [trim,if_neg (not_le.mpr ((mem_filter.mp h).2 : x i < 0))]
      exact neg_nonpos.mpr (le_max_left ..)
    exact le_rfl
  exact fun _ => mul_nonneg_of_nonpos_of_nonpos (hp _) (hp _)

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.trim_ok
#print axioms Kasumi.PressureWork.trim_improves
#print axioms Kasumi.PressureWork.independent_field
#print axioms Kasumi.PressureWork.positive_field
#print axioms Kasumi.PressureWork.negative_field
