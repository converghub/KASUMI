import PressureWorkSharpStorage
import PressureWorkPathWork

/-! Negative work error at both endpoints does not preclude positive error inside the same storage segment. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical

theorem two_error {s : ℝ} (hs : 0 ≤ s) (a : ℝ) (ha : (2+s)*a=2)
    (b f : ℝ) :
    error (twoCell s hs) (fun _ => 2) (alternating b) (fun _ => f) (alternating a) =
      (4-f^2)/2-s*b^2-2*a := by
  rw [error,stored,value,expanded,sq_sum,sq_sum,sq_sum,sq_sum,sq_sum,dot_sum]
  norm_num [R,grad,twoCell,alternating]
  linear_combination a * ha

theorem midpoint_graph :
    interpolate (twoCell 0 le_rfl) (twoCell 2 zero_le_two)
      (show (1/2:ℝ) ∈ Set.Icc 0 1 from ⟨by norm_num,by norm_num⟩)=twoCell 1 zero_le_one := by
  unfold interpolate twoCell
  have he (I : Type) (a b c : ℝ) (h : (a+b)/2=c) :
      convex (1/2:ℝ) (fun _ : I => a) (fun _ => b)=(fun _ => c) := by
    funext
    rw [convex_value]
    linarith only [h]
  simp only [he Unit 1 1 1 (by norm_num),he Bool 0 2 1 (by norm_num)]

theorem negative_endpoints :
    let u : Vec Unit := fun _ => 2
    let f : Vec Unit := fun _ => 1/2
    let p := alternating (2/3)
    Solves (twoCell 0 le_rfl) u (alternating 1) ∧
    Solves (twoCell 1 zero_le_one) u p ∧
    Solves (twoCell 2 zero_le_two) u (alternating (1/2)) ∧
    error (twoCell 0 le_rfl) u p f (alternating 1)= -1/8 ∧
    error (twoCell 1 zero_le_one) u p f p=7/72 ∧
    error (twoCell 2 zero_le_two) u p f (alternating (1/2))= -1/72 := by
  refine ⟨two_load le_rfl _ (by norm_num),two_load zero_le_one _ (by norm_num),
    two_load zero_le_two _ (by norm_num),?_⟩
  dsimp
  rw [two_error _ 1 (by norm_num),two_error _ (2/3) (by norm_num),
    two_error _ (1/2) (by norm_num)]
  norm_num

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.two_error
#print axioms Kasumi.PressureWork.midpoint_graph
#print axioms Kasumi.PressureWork.negative_endpoints
