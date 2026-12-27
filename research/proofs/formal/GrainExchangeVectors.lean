import RigidInterface
import Mathlib.Data.Real.Sqrt

/-! Elementary identities for the same oriented vectors used by the contact law.
Here all sums are finite. -/
noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

abbrev Axis := Fin 3
def unit (d : Axis) : V := fun i => if i=d then 1 else 0

theorem dot_right_add (x y z : V) : dot x (y+z) = dot x y + dot x z := by
  rw [comm,dot_add,comm x y,comm x z]

theorem dot_right_sub (x y z : V) : dot x (y-z) = dot x y - dot x z := by
  rw [comm,dot_sub,comm x y,comm x z]

theorem dot_right_smul (x y : V) (r : ℝ) : dot x (r • y) = r*dot x y := by
  rw [comm,dot_smul,comm]

theorem dot_axis (d : Axis) (x : V) : dot (unit d) x = x d := by
  simp [dot,unit,ite_mul]

theorem part_axis (x : V) : (∑ d, x d • unit d) = x := by
  funext i
  simp [unit,sum_apply,mul_ite]

theorem cross_la (x y z : V) : cross (x+y) z = cross x z + cross y z := by
  funext i
  simp only [cross,Pi.add_apply]
  split_ifs <;> ring

theorem cross_ra (x y z : V) : cross x (y+z) = cross x y + cross x z := by
  funext i
  simp only [cross,Pi.add_apply]
  split_ifs <;> ring

theorem cross_ls (x y : V) (r : ℝ) : cross (r • x) y = r • cross x y := by
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,cross]
  split_ifs <;> ring

theorem cross_rs (x y : V) (r : ℝ) : cross x (r • y) = r • cross x y := by
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,cross]
  split_ifs <;> ring

theorem cross_self (x : V) : cross x x = 0 := by
  funext i
  simp only [cross,Pi.zero_apply]
  split_ifs <;> ring

theorem cross_rev (x y : V) : cross x y = -cross y x := by
  funext i
  simp only [cross,Pi.neg_apply]
  split_ifs <;> ring

theorem cross_axial (r w : V) :
    cross r (cross w r) = dot r r • w - dot r w • r := by
  rw [← RigidInterface.triple,cross_rev w r,show -cross r w = (-1:ℝ) • cross r w by simp,
      cross_rs,cross_rev]
  simp

theorem cross_abs (r w : V) :
    dot (cross w r) (cross w r) = dot w (cross r (cross w r)) := by
  exact (dual w r _).symm

theorem vector_sq (x y : V) :
    dot (x+y) (x+y) = dot x x + 2*dot x y + dot y y := by
  rw [dot_add,dot_right_add,dot_right_add,comm y x]
  ring

theorem vector_sub_sq (x y : V) :
    dot (x-y) (x-y) = dot x x - 2*dot x y + dot y y := by
  rw [dot_sub,dot_right_sub,dot_right_sub,comm y x]
  ring

theorem dot_zero_vec (x : V) : dot x 0 = 0 := by simp [dot]

variable {A : Type*} [Fintype A]
theorem dot_sum (x : V) (y : A → V) : dot x (∑ i, y i) = ∑ i, dot x (y i) := by
  simp only [dot,sum_apply,mul_sum]
  rw [sum_comm]

theorem sum_dot (x : A → V) (y : V) : dot (∑ i, x i) y = ∑ i, dot (x i) y := by
  rw [comm,dot_sum]
  exact sum_congr rfl fun i _ => comm _ _

theorem cross_sum (x : V) (y : A → V) : cross x (∑ i, y i) = ∑ i, cross x (y i) := by
  funext d
  rw [← dot_axis d (cross x (∑ i, y i)),← dot_axis d ((∑ i, cross x (y i)) : V),dot_sum,dual,dot_sum]
  exact sum_congr rfl fun i _ => (dual _ _ _).symm

theorem sum_cross (x : A → V) (y : V) : cross (∑ i, x i) y = ∑ i, cross (x i) y := by
  rw [cross_rev,cross_sum,← sum_neg_distrib]
  exact sum_congr rfl fun i _ => (cross_rev _ _).symm

theorem vector_ext {x y : V} (h : ∀ v, dot v x = dot v y) : x = y := by
  funext d
  simpa only [dot_axis] using h (unit d)

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.dot_right_add
#print axioms Kasumi.GrainExchange.dot_right_sub
#print axioms Kasumi.GrainExchange.dot_right_smul
#print axioms Kasumi.GrainExchange.dot_axis
#print axioms Kasumi.GrainExchange.part_axis
#print axioms Kasumi.GrainExchange.cross_la
#print axioms Kasumi.GrainExchange.cross_ra
#print axioms Kasumi.GrainExchange.cross_ls
#print axioms Kasumi.GrainExchange.cross_rs
#print axioms Kasumi.GrainExchange.cross_self
#print axioms Kasumi.GrainExchange.cross_rev
#print axioms Kasumi.GrainExchange.cross_axial
#print axioms Kasumi.GrainExchange.cross_abs
#print axioms Kasumi.GrainExchange.vector_sq
#print axioms Kasumi.GrainExchange.vector_sub_sq
#print axioms Kasumi.GrainExchange.dot_zero_vec
#print axioms Kasumi.GrainExchange.dot_sum
#print axioms Kasumi.GrainExchange.sum_dot
#print axioms Kasumi.GrainExchange.cross_sum
#print axioms Kasumi.GrainExchange.sum_cross
#print axioms Kasumi.GrainExchange.vector_ext
