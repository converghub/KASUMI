import GrainExchangeAccelerate
import GrainExchangeSharpError

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

variable {B C F : Type*} [Fintype B] [Fintype C] [Fintype F]
variable (a : Exchange B C F) (u : F → ℝ) (z : B → Motion)

open Module ExactCG FullKrylov
variable (d : Point B → ℝ) (t : ℝ)

/-! The accelerated proposal is exactly the first weighted CG impulse
for complete slip removal with zero start. For positive resistance the
same two aggregate scalars determine the first implicit step. -/

theorem first_cg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (A : E →ₗ[ℝ] E) (b : E) :
    solve M A b 0 1 = (M b b / M b (A b)) • b := by
  simp only [solve,run,map_zero,sub_zero,step]
  split
  · rename_i hh
    rw [map_zero,sub_zero] at hh
    simp [hh]
  · simp only [nextState,alpha,zero_add]

variable (hd : ∀ q, 0 < d q)
include hd

theorem drive_square :
    form a d (drive a u z d) (drive a u z d) = floorPay a u z d 1 := by
  rw [form_drive _ _ _ _ _ hd,pair_comm,pair_eval,drive_unit,
    ← spread_work,trial_work]

theorem drive_cost :
    form a d (drive a u z d) (act a d (drive a u z d)) = responseCost a u z d := by
  rw [form_apply _ _ _ _ hd,gram_cost,drive_unit,responseCost]

theorem first_accelerated :
    iterate a u z d 0 1 = trial a u z d (adaptive a u z d) := by
  rw [iterate,first_cg,drive_square _ _ _ _ hd,drive_cost _ _ _ _ hd,
    drive_unit,trial_smul _ _ _ _ (adaptive a u z d)]
  rfl

theorem first_drag :
    implicitTrial a u z d t 1 =
      trial a u z d (floorPay a u z d 1 / (responseCost a u z d + t * floorPay a u z d 1)) := by
  rw [implicitTrial,first_cg,implicit_eval,map_add,map_smul,smul_eq_mul,
    drive_square _ _ _ _ hd,drive_cost _ _ _ _ hd,drive_unit]
  exact (trial_smul _ _ _ _ _).symm

theorem first_optimal (hc : Closed a.grid u) (θ : ℝ) :
    reduction a u z (iterate a u z d 0 1) - achieved a u z d θ =
      responseCost a u z d * (θ - adaptive a u z d)^2 := by
  rw [first_accelerated _ _ _ _ hd]
  exact adaptive_optimal _ _ _ _ hc _

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.first_cg
#print axioms Kasumi.GrainExchange.drive_square
#print axioms Kasumi.GrainExchange.drive_cost
#print axioms Kasumi.GrainExchange.first_accelerated
#print axioms Kasumi.GrainExchange.first_drag
#print axioms Kasumi.GrainExchange.first_optimal
