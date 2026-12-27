import GrainExchangeDrag

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

variable {B C F : Type*} [Fintype B] [Fintype C] [Fintype F]
variable (a : Exchange B C F) (u : F → ℝ) (z : B → Motion)

open Module ExactCG FullKrylov
variable (d : Point B → ℝ) (t : ℝ)

/-! A residual certificate for any supplied impulse array, including
early Krylov iterates. It uses the current operator and input data only.
The modeled solution appears solely on the error side of the inequalities. -/

variable (J K : Impulses B)
def weightedSq := form a d J J
def residualSq := weightedSq a d (dragResidual a u z d t J)
def stateError :=
  totalK a
    (faceNext a.grid a.cell u (spread a.map J) - faceNext a.grid a.cell u (spread a.map K))
    (grainNext a.body z K - grainNext a.body z J)
def functional := reduction a u z J - t * weightedSq a d J

theorem state_error :
    stateError a u z J K = pair (K-J) (gram a (K-J)) := by
  rw [stateError,post_faces,post_faces,post_body,post_body,gram_kinetic,map_sub,map_sub,
    sub_sub_sub_cancel_left,add_sub_add_left_eq_sub]

theorem consistency (h : dragLaw a u z d t K) :
    dragResidual a u z d t J = implicitOp a d t (K-J) := by
  rw [dragResidual,map_sub]
  rw [show implicitOp a d t K = drive a u z d from h]

theorem expanded_sq (s : ℝ) :
    weightedSq a d (J+s • K) =
      weightedSq a d J + 2*s * form a d J K + s^2 * weightedSq a d K := by
  simp only [weightedSq,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
    smul_eq_mul,form_symmetry a d K J]
  ring

variable (hd : ∀ q, 0 < d q)
include hd

theorem residual_exact (h : dragLaw a u z d t K) :
    residualSq a u z d t J =
      weightedSq a d (act a d (K-J)) + 2*t * stateError a u z J K +
      t^2 * weightedSq a d (K-J) := by
  rw [residualSq,consistency _ _ _ _ _ _ _ h,implicit_eval,expanded_sq,
    form_symmetry,form_apply _ _ _ _ hd,state_error]

theorem residual_square (h : dragLaw a u z d t K) :
    residualSq a u z d t J - 4*t * stateError a u z J K =
      weightedSq a d (act a d (K-J) + (-t) • (K-J)) := by
  rw [residual_exact _ _ _ _ _ _ _ hd h,expanded_sq,form_symmetry,form_apply _ _ _ _ hd,
    state_error]
  ring

theorem objective_exact (hc : Closed a.grid u) (h : dragLaw a u z d t K) :
    functional a u z d t K - functional a u z d t J =
      stateError a u z J K + t * weightedSq a d (K-J) := by
  have key (X : Impulses B) :
      functional a u z d t X =
        2*form a d X (implicitOp a d t K) - form a d X (implicitOp a d t X) := by
    rw [functional,energy_objective _ _ _ _ hc,show implicitOp a d t K = drive a u z d from h,
      form_drive _ _ _ _ _ hd,implicit_energy _ _ _ _ hd,weightedSq]
    ring
  rw [key,key,state_error,weightedSq,← implicit_energy _ _ _ _ hd]
  simp only [map_sub,LinearMap.sub_apply,implicit_symmetry a d t K J hd]
  ring

variable (ht : 0 < t)
include ht

theorem state_bound (h : dragLaw a u z d t K) :
    stateError a u z J K ≤ residualSq a u z d t J / (4*t) := by
  rw [le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) ht),mul_comm,← sub_nonneg,
    residual_square _ _ _ _ _ _ _ hd h]
  exact form_nn _ _ _ hd

theorem packet_bound (h : dragLaw a u z d t K) :
    weightedSq a d (K-J) ≤ residualSq a u z d t J / t^2 := by
  rw [le_div_iff₀ (sq_pos_of_pos ht),mul_comm,residual_exact _ _ _ _ _ _ _ hd h]
  rw [state_error]
  exact le_add_of_nonneg_left (add_nonneg (form_nn _ _ _ hd)
    (mul_nonneg (mul_pos (by norm_num) ht).le (gram_nn _ _)))

theorem objective_bound (hc : Closed a.grid u) (h : dragLaw a u z d t K) :
    functional a u z d t J ≤ functional a u z d t K ∧
    functional a u z d t K ≤ functional a u z d t J + residualSq a u z d t J / t := by
  rw [← sub_nonneg,← sub_le_iff_le_add',objective_exact _ _ _ _ _ _ _ hd hc h,
    le_div_iff₀ ht,residual_exact _ _ _ _ _ _ _ hd h,state_error]
  refine ⟨add_nonneg (gram_nn _ _) (mul_nonneg ht.le (form_nn _ _ _ hd)),?_⟩
  have hx : 0 ≤ weightedSq a d (act a d (K-J)) := form_nn _ _ _ hd
  linarith only [hx,mul_nonneg ht.le (gram_nn a (K-J))]

theorem posterior :
    let K := implicitImpulse a u z d t
    stateError a u z J K ≤ residualSq a u z d t J / (4*t) ∧
      weightedSq a d (K-J) ≤ residualSq a u z d t J / t^2 := by
  have h := (drag_unique a u z d t _ hd ht).mpr rfl
  exact ⟨state_bound _ _ _ _ _ _ _ hd ht h,packet_bound _ _ _ _ _ _ _ hd ht h⟩

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.state_error
#print axioms Kasumi.GrainExchange.consistency
#print axioms Kasumi.GrainExchange.expanded_sq
#print axioms Kasumi.GrainExchange.residual_exact
#print axioms Kasumi.GrainExchange.residual_square
#print axioms Kasumi.GrainExchange.objective_exact
#print axioms Kasumi.GrainExchange.state_bound
#print axioms Kasumi.GrainExchange.packet_bound
#print axioms Kasumi.GrainExchange.objective_bound
#print axioms Kasumi.GrainExchange.posterior
