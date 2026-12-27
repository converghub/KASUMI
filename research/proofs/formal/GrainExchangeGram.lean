import GrainExchangeResponse

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

variable {B C F : Type*} [Fintype B] [Fintype C] [Fintype F]
variable (a : Exchange B C F) (u : F → ℝ) (z : B → Motion)

/-! The null space of the positive semidefinite response consists of
impulses producing no velocity change. Consequently the updated velocities
are unique whenever complete slip removal is attained. -/

def gram : Impulses B →ₗ[ℝ] Impulses B where
  toFun := removed a
  map_add' J K := by
    apply pair_ext
    intro T
    rw [removed_symmetric,map_add,map_add pair,LinearMap.add_apply,
      removed_symmetric a T J,removed_symmetric a T K]
  map_smul' t J := by
    apply pair_ext
    intro T
    rw [removed_symmetric,map_smul,map_smul pair,LinearMap.smul_apply,RingHom.id_apply,
      removed_symmetric]

variable (J K : Impulses B)
theorem gram_action : gram a J = removed a J := rfl

theorem gram_symmetry : pair J (gram a K) = pair K (gram a J) := by
  rw [pair_comm,pair_comm K,gram_action,gram_action,removed_symmetric]

theorem gram_cost : pair J (gram a J) = exchangeCost a J (spread a.map J) := by
  rw [pair_comm,gram_action,removed_energy]

theorem gram_nn : 0 ≤ pair J (gram a J) := by
  rw [gram_cost]
  exact exchange_cost_nn _ _ _

theorem gram_kinetic :
    pair J (gram a J) = totalK a (faceKick a J) (bodyKick a J) := by
  rw [gram_cost,exchangeCost,totalK,add_comm,rigidCost,populationK,fluidCost,carrierK]
  congr 1
  refine sum_congr rfl ?_
  intro f _
  rw [face_kick,freeCost,allCost]
  have h := face_positive a.grid a.cell a.pos f
  split
  · field_simp
    ring
  · ring

theorem total_zero : totalK a u z = 0 ↔ u = 0 ∧ z = 0 := by
  have hf (f : F) := mul_nonneg (face_positive a.grid a.cell a.pos f).le (sq_nonneg (u f))
  have hg (b : B) := kinetic_nonnegative (a.body b) (z b)
  rw [totalK,carrierK,populationK,
    add_eq_zero_iff_of_nonneg (sum_nonneg fun f _ => hf f) (sum_nonneg fun b _ => hg b),
    sum_eq_zero_iff_of_nonneg (fun f _ => hf f),sum_eq_zero_iff_of_nonneg (fun b _ => hg b),
    funext_iff,funext_iff]
  simp only [mem_univ,forall_const,mul_eq_zero,(face_positive a.grid a.cell a.pos _).ne',
    false_or,sq_eq_zero_iff,kinetic_zero,Pi.zero_apply]

theorem gram_null :
    pair J (gram a J) = 0 ↔ faceKick a J = 0 ∧ bodyKick a J = 0 := by
  rw [gram_kinetic,total_zero]

theorem null_kicks :
    gram a J = 0 ↔ faceKick a J = 0 ∧ bodyKick a J = 0 := by
  refine ⟨fun h => (gram_null _ _).mp (by rw [h,map_zero]),?_⟩
  rintro ⟨h₁,h₂⟩
  have h : faceKick a J = faceKick a 0 := by rw [h₁,map_zero]
  have k : bodyKick a J = bodyKick a 0 := by rw [h₂,map_zero]
  change removed a J = _
  rw [removed,h,k]
  exact map_zero (gram a)

theorem gram_zero : pair J (gram a J) = 0 ↔ gram a J = 0 := by
  rw [gram_null,null_kicks]

theorem compatible_slip (hc : Closed a.grid u) (h : gram a J = 0) :
    pair J (misfit a u z) = 0 := by
  rw [pair_comm,pair_eval,← spread_work]
  apply null_work _ _ _ _ _ hc
  rw [← gram_cost,gram_zero]
  exact h

theorem slip_update :
    misfit a (faceNext a.grid a.cell u (spread a.map J)) (grainNext a.body z J) =
      misfit a u z - gram a J := final_slip _ _ _ _

theorem unique_state (h : gram a J = gram a K) :
    faceNext a.grid a.cell u (spread a.map J) = faceNext a.grid a.cell u (spread a.map K) ∧
      grainNext a.body z J = grainNext a.body z K := by
  have ht := (null_kicks a (J-K)).mp (by rw [map_sub,h,sub_self])
  simp only [map_sub,sub_eq_zero] at ht
  rw [post_faces,post_faces,post_body,post_body,ht.1,ht.2]
  exact ⟨rfl,rfl⟩

theorem energy_objective (hc : Closed a.grid u) :
    reduction a u z J = 2*pair J (misfit a u z) - pair J (gram a J) := by
  rw [ideal_direct _ _ _ _ hc,gram_cost,pair_comm,pair_eval]

theorem no_slip_best (hc : Closed a.grid u) (h : gram a K = misfit a u z) :
    reduction a u z K - reduction a u z J = pair (J-K) (gram a (J-K)) := by
  rw [energy_objective _ _ _ _ hc,energy_objective _ _ _ _ hc,← h]
  simp only [map_sub,LinearMap.sub_apply,gram_symmetry a K J]
  ring

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.gram_action
#print axioms Kasumi.GrainExchange.gram_symmetry
#print axioms Kasumi.GrainExchange.gram_cost
#print axioms Kasumi.GrainExchange.gram_nn
#print axioms Kasumi.GrainExchange.gram_kinetic
#print axioms Kasumi.GrainExchange.total_zero
#print axioms Kasumi.GrainExchange.gram_null
#print axioms Kasumi.GrainExchange.null_kicks
#print axioms Kasumi.GrainExchange.gram_zero
#print axioms Kasumi.GrainExchange.compatible_slip
#print axioms Kasumi.GrainExchange.slip_update
#print axioms Kasumi.GrainExchange.unique_state
#print axioms Kasumi.GrainExchange.energy_objective
#print axioms Kasumi.GrainExchange.no_slip_best
