import GrainExchangeSolve

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

variable {B C F : Type*} [Fintype B] [Fintype C] [Fintype F]
variable (a : Exchange B C F) (u : F → ℝ) (z : B → Motion)

/-! Storage dimension of the two physical increments bounds the rank,
even when many markers share a single cell. Only free face coordinates
are counted. -/

open Module
abbrev Live := {f : F // a.grid.free f = true}
def compactKick : Impulses B →ₗ[ℝ] ((Live a → ℝ) × (B → Motion)) where
  toFun J := (fun f => faceKick a J f.val, bodyKick a J)
  map_add' J K := by
    rw [map_add,map_add]
    rfl
  map_smul' t J := by
    rw [map_smul,map_smul]
    rfl

theorem compact_null (J : Impulses B) :
    compactKick a J = 0 ↔ gram a J = 0 := by
  rw [null_kicks]
  constructor
  · intro h
    refine ⟨?_,congrArg Prod.snd h⟩
    funext f
    by_cases hf : a.grid.free f=true
    · exact congrFun (congrArg Prod.fst h) (⟨f,hf⟩ : Live a)
    · simp [face_kick,hf]
  · rintro ⟨hf,hb⟩
    change ((fun f : Live a => faceKick a J f.val),bodyKick a J) = _
    rw [hf,hb]
    rfl

theorem impulse_dimension (B : Type*) [Fintype B] :
    finrank ℝ (Impulses B) = 18 * Fintype.card B := by
  rw [finrank_pi_fintype]
  simp only [V,Axis,Point,Slot,finrank_pi,Fintype.card_fin,sum_const,card_univ,
    Fintype.card_prod,Fintype.card_bool,smul_eq_mul]
  ring

omit [Fintype B] in
theorem face_dimension : finrank ℝ (Live a → ℝ) = Fintype.card (Live a) := finrank_pi ℝ

theorem body_dimension (B : Type*) [Fintype B] :
    finrank ℝ (B → Motion) = 6 * Fintype.card B := by
  rw [finrank_pi_fintype]
  simp only [Motion,V,finrank_prod,finrank_pi,Fintype.card_fin,sum_const,card_univ,smul_eq_mul]
  ring

def ceilingSteps := min (18 * Fintype.card B) (Fintype.card (Live a) + 6 * Fintype.card B)

variable (d : Point B → ℝ) (x : Impulses B)
theorem same_rank (hd : ∀ q, 0 < d q) :
    finrank ℝ (LinearMap.range (act a d)) = finrank ℝ (LinearMap.range (compactKick a)) := by
  have hk : LinearMap.ker (act a d) = LinearMap.ker (compactKick a) := by
    ext J
    rw [LinearMap.mem_ker,LinearMap.mem_ker,act_null _ _ _ hd,compact_null]
  have h := LinearMap.finrank_range_add_finrank_ker (act a d)
  rw [hk] at h
  exact Nat.add_right_cancel (h.trans (LinearMap.finrank_range_add_finrank_ker (compactKick a)).symm)

theorem rank_bound (hd : ∀ q, 0 < d q) :
    finrank ℝ (LinearMap.range (act a d)) ≤ ceilingSteps a := by
  rw [same_rank _ _ hd]
  apply le_min
  · rw [← impulse_dimension]
    exact LinearMap.finrank_range_le _
  · rw [← face_dimension,← body_dimension,← finrank_prod]
    exact Submodule.finrank_le _

theorem finite_steps (hd : ∀ q, 0 < d q) (hc : Closed a.grid u) :
    index a u z d x ≤ ceilingSteps a :=
  (index_rank _ _ _ _ _ hd hc).trans (rank_bound a d hd)

theorem finite_solution (hd : ∀ q, 0 < d q) (hc : Closed a.grid u) :
    stuck a u z (iterate a u z d x (ceilingSteps a)) :=
  (slip_cg_iff _ _ _ _ _ hd hc _).mpr (finite_steps _ _ _ _ _ hd hc)

theorem overlap_kernel (hd : ∀ q, 0 < d q) :
    12 * Fintype.card B ≤ Fintype.card (Live a) + finrank ℝ (LinearMap.ker (act a d)) := by
  have h := LinearMap.finrank_range_add_finrank_ker (act a d)
  rw [impulse_dimension] at h
  have h' := (rank_bound a d hd).trans (min_le_right _ _)
  omega

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.compact_null
#print axioms Kasumi.GrainExchange.impulse_dimension
#print axioms Kasumi.GrainExchange.face_dimension
#print axioms Kasumi.GrainExchange.body_dimension
#print axioms Kasumi.GrainExchange.same_rank
#print axioms Kasumi.GrainExchange.rank_bound
#print axioms Kasumi.GrainExchange.finite_steps
#print axioms Kasumi.GrainExchange.finite_solution
#print axioms Kasumi.GrainExchange.overlap_kernel
