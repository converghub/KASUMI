import BuriedRisk

/-! Finite Rolle descent for signed moment extrema. The last derivative only needs a shape constraint. -/
noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology


abbrev Jet := ℕ → ℝ → ℝ

/-- D i = (-1)^i/i! times the i-th derivative. -/
def Chain (a : Range) (N : ℕ) (D : Jet) : Prop :=
  ∀ (i : ℕ), i+1<N → ∀ x, Admits a x →
    HasStrictDerivAt (D i) (-((i:ℝ)+1)*D (i+1) x) x

def Strong (a : Range) (f : ℝ → ℝ) : Prop :=
  ∀ x y z, a.lo<x → x<y → y<z → z<a.hi →
    (z-x)*f y < (z-y)*f x+(y-x)*f z

variable {a : Range} {U : Finset ℝ} {g h : ℝ → ℝ}

theorem rolled (hd : ∀ p ∈ Ioo a.lo a.hi, HasDerivAt g (h p) p)
    (hu : ∀ p ∈ U, p ∈ Ioo a.lo a.hi ∧ g p=0) :
    ∃ V : Finset ℝ, U.card ≤ V.card+1 ∧ ∀ p ∈ V, p ∈ Ioo a.lo a.hi ∧ h p=0 := by
  classical
  have pair (i : ℝ × ℝ) : ∃ z : ℝ, i.1 ∈ U → i.2 ∈ U → i.1 < i.2 →
      z ∈ Ioo i.1 i.2 ∧ h z=0 := by
    by_cases hh : i.1 ∈ U ∧ i.2 ∈ U ∧ i.1 < i.2
    · obtain ⟨h₁,h₂,ht⟩ := hh
      have sub : Icc i.1 i.2 ⊆ Ioo a.lo a.hi := fun z hz =>
        ⟨(hu _ h₁).1.1.trans_le hz.1,hz.2.trans_lt (hu _ h₂).1.2⟩
      obtain ⟨z,hz,he⟩ := exists_deriv_eq_zero ht (show ContinuousOn g (Icc i.1 i.2) from
        fun p hp => (hd _ (sub hp)).continuousAt.continuousWithinAt)
        ((hu _ h₁).2.trans (hu _ h₂).2.symm)
      exact ⟨z,fun _ _ _ => ⟨hz,(hd _ (sub (Ioo_subset_Icc_self hz))).deriv.symm.trans he⟩⟩
    exact ⟨0,fun h₁ h₂ ht => (hh ⟨h₁,h₂,ht⟩).elim⟩
  choose w hw using pair
  let V := ((U ×ˢ U).image w).filter (fun p => p ∈ Ioo a.lo a.hi ∧ h p=0)
  refine ⟨V,?_,fun p hp => (Finset.mem_filter.mp hp).2⟩
  refine le_trans (Finset.card_le_diff_of_interleaved (s:=U) (t:=V) ?_)
    (Nat.succ_le_succ (Finset.card_le_card (Finset.sdiff_subset (s:=V) (t:=U))))
  intro x hx y hy hxy _
  obtain ⟨hz,he⟩ := hw (x,y) hx hy hxy
  refine ⟨w (x,y),mem_filter.mpr ⟨Finset.mem_image_of_mem _
    (Finset.mem_product.mpr ⟨hx,hy⟩),⟨(hu x hx).1.1.trans hz.1,hz.2.trans (hu y hy).1.2⟩,he⟩,hz⟩

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.rolled
