import ImpactConeHomogeneous

/-! A certificate for the empty intersection of a polyhedron with a partly open orthant. A zero upper value refutes feasibility precisely when a required positive coordinate has positive cost. -/
noncomputable section
namespace Kasumi.Impact.Cone
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I J L : Type} [Fintype I]

variable [Fintype J] {A : J → I → K} {b : I → K} {d : J → K}


def Separator (A : J → I → K) (b : I → K) (d : J → K) (v : I → K) :=
  (∀ i, 0 ≤ v i) ∧ (∀ j, 0 ≤ pair v (A j)) ∧
   pair v b ≤ 0 ∧ pair v b < ∑ j, d j*pair v (A j)

theorem strict_iff (hd : ∀ j, 0 ≤ d j) :
    ¬Fits A b d ↔ ∃ v, Separator A b d v := by
  rw [exact_lift hd,infeasible_iff]
  refine exists_congr fun v => ?_
  have hn : pair v (homogenize A b none) = -pair v b := by
    simp only [pair,homogenize,mul_neg,sum_neg_distrib]
  have he : pair v (shift A b d) = pair v b-∑ j, d j*pair v (A j) := by
    exact (pair_sub v b (act univ A d)).trans (by rw [flip])
  rw [he,sub_neg]
  constructor
  · rintro ⟨hv,hh,h⟩
    have ha := hh none (mem_univ _)
    rw [hn,neg_nonneg] at ha
    exact ⟨hv,fun j => hh (some j) (mem_univ _),ha,h⟩
  rintro ⟨hv,hh,ha,h⟩
  refine ⟨hv,fun k _ => ?_,h⟩
  cases k with
  | none => rwa [hn,neg_nonneg]
  | some j => exact hh j

end Kasumi.Impact.Cone
#print axioms Kasumi.Impact.Cone.strict_iff
