import WeightedGraph
import FullKrylov
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Module

/-! Nonnegative weights allow storage to vanish on arbitrary sets. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {I : Type*} [Fintype I] (w : I → ℝ) (x y : I → ℝ)

abbrev Vec (I : Type*) := I → ℝ
abbrev bil (w : Vec I) := WeightedGraph.pair w
abbrev dot (I : Type*) [Fintype I] := bil (fun _ : I => 1)
def sqN (w x : Vec I) := bil w x x
def len (w x : Vec I) := Real.sqrt (sqN w x)
def diagonal (w : Vec I) : Vec I →ₗ[ℝ] Vec I where
  toFun v i := w i*v i
  map_add' a b := by ext; simp [mul_add]
  map_smul' c z := by ext; simp [mul_left_comm]

theorem bil_sum : bil w x y = ∑ i, w i*x i*y i := rfl
theorem dot_sum : dot I x y = ∑ i, x i*y i := by simp [dot,bil_sum]
theorem commute : bil w x y = bil w y x := WeightedGraph.symm w x y
theorem dot_comm : dot I x y = dot I y x := commute _ _ _
theorem diag_dot : dot I x (diagonal w y) = bil w x y := by
  simp only [dot_sum,bil_sum,diagonal,LinearMap.coe_mk,AddHom.coe_mk]
  exact sum_congr rfl (fun _ _ => by ring)
theorem dot_pos (hx : x ≠ 0) : 0 < dot I x x :=
  WeightedGraph.pos (fun _ => one_pos) x hx
theorem sq_sum : sqN w x = ∑ i, w i*(x i)^2 := by
  simp only [sqN,bil_sum,pow_two,mul_assoc]
theorem sq_origin : sqN w 0 = 0 := by simp [sqN]
theorem sq_scale (r : ℝ) : sqN w (r • x) = r^2 * sqN w x := by
  simp only [sqN,map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring
theorem sq_add : sqN w (x+y) = sqN w x + 2*bil w x y + sqN w y := by
  simp only [sqN,map_add,LinearMap.add_apply,commute w y x]
  ring
theorem sq_sub : sqN w (x-y) = sqN w x - 2*bil w x y + sqN w y := by
  simp only [sqN,map_sub,LinearMap.sub_apply,commute w y x]
  ring
theorem sq_flip : sqN w (x-y) = sqN w (y-x) := by rw [sq_sub,sq_sub,commute w x y]; ring
theorem norm_nonneg : 0 ≤ len w x := Real.sqrt_nonneg _
theorem norm_scale (r : ℝ) : len w (r • x) = |r| * len w x := by
  rw [len,sq_scale,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]; rfl
theorem sq_pos (hw : ∀ i, 0 < w i) (hx : x ≠ 0) : 0 < sqN w x :=
  WeightedGraph.pos hw x hx
variable {w} (hw : ∀ i, 0 ≤ w i)
include hw
theorem sq_nonnegative : 0 ≤ sqN w x := by
  rw [sq_sum]
  exact sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
theorem len_squared : len w x ^ 2 = sqN w x := Real.sq_sqrt (sq_nonnegative x hw)
theorem null_iff : sqN w x = 0 ↔ ∀ i, w i*x i=0 := by
  rw [sq_sum,sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))]
  simp

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.bil_sum
#print axioms Kasumi.PressureWork.dot_sum
#print axioms Kasumi.PressureWork.commute
#print axioms Kasumi.PressureWork.dot_comm
#print axioms Kasumi.PressureWork.diag_dot
#print axioms Kasumi.PressureWork.dot_pos
#print axioms Kasumi.PressureWork.sq_sum
#print axioms Kasumi.PressureWork.sq_origin
#print axioms Kasumi.PressureWork.sq_scale
#print axioms Kasumi.PressureWork.sq_add
#print axioms Kasumi.PressureWork.sq_sub
#print axioms Kasumi.PressureWork.sq_flip
#print axioms Kasumi.PressureWork.norm_nonneg
#print axioms Kasumi.PressureWork.norm_scale
#print axioms Kasumi.PressureWork.sq_pos
#print axioms Kasumi.PressureWork.sq_nonnegative
#print axioms Kasumi.PressureWork.len_squared
#print axioms Kasumi.PressureWork.null_iff
