import Mathlib.Analysis.Calculus.LocalExtr.Polynomial

noncomputable section
namespace Kasumi.Buried.Stationary

open Finset Set Polynomial
open scoped Polynomial

/-- Putting one stationary point to the left of all observed roots saves
    one degree in the count, even when some roots have multiplicity. -/
theorem counted_roots (P : ℝ[X]) (z : ℝ) (U : Finset ℝ)
    (hp : P ≠ 0) (hs : P.derivative.eval z = 0)
    (hr : ∀ u ∈ U, z < u ∧ P.eval u = 0) :
    U.card ≤ P.natDegree - 1 := by
  by_cases hd : derivative P = 0
  · have he : ∀ u, u ∉ U := by
      intro u hu
      have hv := (hr u hu).2
      rw [eq_C_of_derivative_eq_zero hd,eval_C] at hv
      apply hp
      rw [eq_C_of_derivative_eq_zero hd,hv,map_zero]
    have hu : U = ∅ := by ext u; simp [he]
    simp [hu]
  let V := (derivative P).roots.toFinset
  have hz : z ∈ V := by
    rw [show V = (derivative P).roots.toFinset from rfl,Multiset.mem_toFinset,mem_roots hd]
    exact hs
  have hv : U.card ≤ ((V.erase z) \ U).card + 1 := by
    apply Finset.card_le_diff_of_interleaved
    intro x hx y hy hxy _
    obtain ⟨t,ht,ht'⟩ := exists_deriv_eq_zero hxy P.continuousOn
      ((hr x hx).2.trans (hr y hy).2.symm)
    refine ⟨t,Finset.mem_erase.mpr ⟨((hr x hx).1.trans ht.1).ne',?_⟩,ht⟩
    rw [show V = (derivative P).roots.toFinset from rfl,Multiset.mem_toFinset,mem_roots hd,
      IsRoot,←P.deriv]
    exact ht'
  have hn : 0 < V.card := Finset.card_pos.mpr ⟨z,hz⟩
  have hsub := Finset.card_le_card (Finset.sdiff_subset (s:=V.erase z) (t:=U))
  have hb : V.card ≤ P.natDegree - 1 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_derivative_le P))
  rw [card_erase_of_mem hz] at hsub
  omega

end Kasumi.Buried.Stationary
#print axioms Kasumi.Buried.Stationary.counted_roots
