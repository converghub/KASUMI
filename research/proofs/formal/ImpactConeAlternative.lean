import ImpactConeEliminate

/-! Finite Farkas alternative over any linearly ordered field. In particular the primal and dual constructions can use the same exact rational data. -/
noncomputable section
namespace Kasumi.Impact.Cone
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I J L : Type} [Fintype I]


theorem weak_iff (s : Finset J) (A : J → I → K) (b : I → K) :
    Primal s A b ↔ Dual s A b := by
  classical
  refine ⟨fun ⟨_,hx,he⟩ _ hv ha => complement hx he hv ha,?_⟩
  induction s using Finset.induction_on generalizing I with
  | empty =>
    intro h
    refine ⟨0,fun _ => le_rfl,fun i => ?_⟩
    have hv (k) : 0 ≤ unit (K:=K) i k := by unfold unit; split <;> simp
    have he := h (unit i) hv (by simp)
    simpa [pair,unit,act] using he
  | @insert j s hj ih =>
    intro h
    exact extend hj (ih _ _ (reduce h))

theorem infeasible_iff (s : Finset J) (A : J → I → K) (b : I → K) :
    ¬Primal s A b ↔ ∃ v : I → K, (∀ i, 0 ≤ v i) ∧
      (∀ j ∈ s, 0 ≤ pair v (A j)) ∧ pair v b < 0 := by
  rw [weak_iff,Dual]
  push_neg
  rfl

end Kasumi.Impact.Cone
#print axioms Kasumi.Impact.Cone.weak_iff
#print axioms Kasumi.Impact.Cone.infeasible_iff
