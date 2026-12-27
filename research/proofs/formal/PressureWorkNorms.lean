import PressureWorkVectors

noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {I : Type*} [Fintype I] (w : I → ℝ) (x y : I → ℝ)

def convex {U : Type*} [AddCommGroup U] [Module ℝ U] (r : ℝ) (a b : U) :=
  (1-r) • a + r • b

omit [Fintype I] in
theorem convex_value (r : ℝ) (i : I) :
    convex r x y i = (1-r)*x i+r*y i := rfl
theorem sq_convex (r : ℝ) :
    sqN w (convex r x y) = (1-r)*sqN w x+r*sqN w y-r*(1-r)*sqN w (x-y) := by
  rw [convex,sq_add,sq_scale,sq_scale,sq_sub]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring
theorem bil_sq (r : ℝ) :
    sqN w (x+r • y) = sqN w x + 2*r*bil w x y + r^2*sqN w y := by
  rw [sq_add,sq_scale,map_smul,smul_eq_mul]
  ring
theorem sq_diff (r : ℝ) :
    sqN w (x-r • y) = sqN w x - 2*r*bil w x y + r^2*sqN w y := by
  rw [sq_sub,sq_scale,map_smul,smul_eq_mul]
  ring

variable {w} (hw : ∀ i, 0 ≤ w i)
include hw

theorem cauchy : bil w x y ≤ len w x * len w y := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun i => Real.sqrt (w i) * x i) (fun i => Real.sqrt (w i) * y i)
  have he (i : I) : Real.sqrt (w i)*x i*(Real.sqrt (w i)*y i) = w i*x i*y i := by
    rw [mul_mul_mul_comm,←pow_two,Real.sq_sqrt (hw i),mul_assoc]
  simp only [he,mul_pow,Real.sq_sqrt (hw _)] at h
  rw [bil_sum,len,len,sq_sum,sq_sum]
  exact h

theorem cauchy_abs : |bil w x y| ≤ len w x * len w y := by
  refine abs_le.mpr ⟨?_,cauchy x y hw⟩
  have h := cauchy x ((-1:ℝ) • y) hw
  rw [norm_scale,map_smul,smul_eq_mul,abs_neg,abs_one,one_mul] at h
  linarith

theorem triangle : len w (x+y) ≤ len w x+len w y := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (norm_nonneg ..) (norm_nonneg ..),?_⟩
  rw [sq_add,add_sq,len_squared x hw,len_squared y hw]
  linarith only [cauchy x y hw]

theorem error_triangle : len w x ≤ len w (x-y) + len w y := by
  simpa only [sub_add_cancel] using triangle (x-y) y hw

omit hw in
theorem len_cap {e : ℝ} (h : sqN w x ≤ e) : len w x ≤ Real.sqrt e :=
  Real.sqrt_le_sqrt h

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.convex_value
#print axioms Kasumi.PressureWork.sq_convex
#print axioms Kasumi.PressureWork.bil_sq
#print axioms Kasumi.PressureWork.sq_diff
#print axioms Kasumi.PressureWork.cauchy
#print axioms Kasumi.PressureWork.cauchy_abs
#print axioms Kasumi.PressureWork.triangle
#print axioms Kasumi.PressureWork.error_triangle
#print axioms Kasumi.PressureWork.len_cap
