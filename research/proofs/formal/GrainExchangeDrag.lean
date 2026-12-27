import GrainExchangeRank
import GrainExchangeShift

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

variable {B C F : Type*} [Fintype B] [Fintype C] [Fintype F]
variable (a : Exchange B C F) (u : F → ℝ) (z : B → Motion)

open Module ExactCG FullKrylov
variable (d : Point B → ℝ) (t : ℝ)

/-! Implicit drag model. The resistance t scales the support diagonal
d/m. At t=0 the equation is sticking. For positive t the impulse is
unique even with a nontrivial kernel. -/

def implicitOp := shifted (act a d) t
def dragResidual (J : Impulses B) := drive a u z d - implicitOp a d t J
def implicitTrial (n : ℕ) := solve (form a d) (implicitOp a d t) (drive a u z d) 0 n
def implicitImpulse := implicitTrial a u z d t (index a u z d 0)
def dragLaw (J : Impulses B) := implicitOp a d t J = drive a u z d

variable (J K : Impulses B)
theorem implicit_eval : implicitOp a d t J = act a d J + t • J := rfl

theorem drag_post :
    dragResidual a u z d t J =
      drive a (faceNext a.grid a.cell u (spread a.map J)) (grainNext a.body z J) d - t • J := by
  rw [← seed_current,seed,dragResidual,implicit_eval,sub_add_eq_sub_sub]

theorem drag_law_iff :
    dragLaw a u z d t J ↔
    drive a (faceNext a.grid a.cell u (spread a.map J)) (grainNext a.body z J) d = t • J := by
  rw [dragLaw,eq_comm,← sub_eq_zero,← dragResidual,drag_post,sub_eq_zero]

theorem implicit_grade :
    grade (implicitOp a d t) (drive a u z d - implicitOp a d t 0) = index a u z d 0 := by
  rw [index,seed,map_zero,map_zero,implicitOp,shift_grade]

variable (hd : ∀ q, 0 < d q)
include hd

theorem implicit_symmetry :
    form a d J (implicitOp a d t K) = form a d K (implicitOp a d t J) := by
  rw [implicit_eval,implicit_eval,map_add,map_add,map_smul,map_smul,
    form_symmetry _ _ J K,act_symmetric _ _ _ _ hd]

theorem implicit_energy :
    form a d J (implicitOp a d t J) = pair J (gram a J) + t * form a d J J := by
  rw [implicit_eval,map_add,map_smul,smul_eq_mul,form_apply _ _ _ _ hd]

theorem implicit_window (hg : ∀ q, factor a q ≤ d q) :
    t * form a d J J ≤ form a d J (implicitOp a d t J) ∧
      form a d J (implicitOp a d t J) ≤ (1+t) * form a d J J := by
  have hh := act_majorized a d J hg
  rw [form_apply _ _ _ _ hd] at hh
  rw [implicit_energy _ _ _ _ hd]
  constructor <;> linarith only [hh,gram_nn a J]

theorem zero_resistance : dragLaw a u z d 0 J ↔ stuck a u z J := by
  rw [dragLaw,implicit_eval,zero_smul,add_zero,act_solve _ _ _ _ _ hd,stuck_iff]

variable (ht : 0 < t)
include ht

theorem implicit_positive (hj : J ≠ 0) : 0 < form a d J (implicitOp a d t J) := by
  rw [implicit_energy _ _ _ _ hd]
  exact add_pos_of_nonneg_of_pos (gram_nn a J) (mul_pos ht (form_pos a d J hd hj))

theorem implicit_injective : Function.Injective (implicitOp a d t) := by
  intro v w h
  apply sub_eq_zero.mp
  by_contra he
  have h₁ := implicit_positive a d t (v-w) hd ht he
  rw [map_sub (implicitOp a d t),h,sub_self,map_zero] at h₁
  exact lt_irrefl _ h₁

theorem drag_cg_iff (n : ℕ) :
    dragLaw a u z d t (implicitTrial a u z d t n) ↔ index a u z d 0 ≤ n := by
  rw [← implicit_grade _ _ _ _ t]
  exact grade_exact _ _ _ _ (form_symmetry a d) (fun Y => form_pos a d Y hd)
    (fun Y Z => implicit_symmetry a d t Y Z hd)
    (fun Y _ => implicit_positive a d t Y hd ht) n

theorem drag_unique :
    dragLaw a u z d t J ↔ J = implicitImpulse a u z d t := by
  have hs : dragLaw a u z d t (implicitImpulse a u z d t) :=
    (drag_cg_iff _ _ _ _ _ hd ht _).mpr le_rfl
  exact ⟨fun h => implicit_injective a d t hd ht (h.trans hs.symm),fun h => h.symm ▸ hs⟩

theorem drag_finite (hc : Closed a.grid u) :
    implicitTrial a u z d t (ceilingSteps a) = implicitImpulse a u z d t :=
  (drag_unique _ _ _ _ _ _ hd ht).mp ((drag_cg_iff _ _ _ _ _ hd ht _).mpr
    (finite_steps a u z d 0 hd hc))

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.implicit_eval
#print axioms Kasumi.GrainExchange.drag_post
#print axioms Kasumi.GrainExchange.drag_law_iff
#print axioms Kasumi.GrainExchange.implicit_grade
#print axioms Kasumi.GrainExchange.implicit_symmetry
#print axioms Kasumi.GrainExchange.implicit_energy
#print axioms Kasumi.GrainExchange.implicit_window
#print axioms Kasumi.GrainExchange.zero_resistance
#print axioms Kasumi.GrainExchange.implicit_positive
#print axioms Kasumi.GrainExchange.implicit_injective
#print axioms Kasumi.GrainExchange.drag_cg_iff
#print axioms Kasumi.GrainExchange.drag_unique
#print axioms Kasumi.GrainExchange.drag_finite
