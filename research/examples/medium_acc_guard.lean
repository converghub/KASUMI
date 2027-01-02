import medium_acc_state

/-! First-contact comparison for a finite family of strict bounds.
The derivatives are one-sided at the endpoint of the interval. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium.Driven
open Set Filter
open scoped Topology

theorem inward_all {ι : Type} [Fintype ι] (f : ι → ℝ → ℝ)
    (h0 : ∀ i, f i 0 < 0) (hc : ∀ i, ContinuousOn (f i) (Icc 0 1))
    (h : ∀ u ∈ Ioc (0:ℝ) 1, ∀ i, f i u = 0 → (∀ j, f j u ≤ 0) →
      ∃ v < (0:ℝ), HasDerivWithinAt (f i) v (Icc 0 1) u) :
    ∀ u ∈ Icc (0:ℝ) 1, ∀ i, f i u < 0 := by
  intro t ht k
  by_contra! hk
  let bad := ⋃ i, {s ∈ Icc (0:ℝ) 1 | 0 ≤ f i s}
  have hb : IsCompact bad := isCompact_iUnion fun i =>
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le continuousOn_const (hc i))
      (fun _ h => h.1)
  have mem {s : ℝ} (hs : s ∈ Icc 0 1) (j : ι) (h : 0 ≤ f j s) : s ∈ bad :=
    mem_iUnion.mpr ⟨j,hs,h⟩
  obtain ⟨u,hu,hmin⟩ := hb.exists_isLeast ⟨t,mem ht k hk⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hu
  change u ∈ Icc (0:ℝ) 1 ∧ 0 ≤ f i u at hi
  have hp := hi.1.1.lt_of_ne (by rintro e; exact (h0 i).not_le (e.symm ▸ hi.2))
  have sub : Ico (0:ℝ) u ⊆ Icc 0 1 :=
    fun _ hs => ⟨hs.1,hs.2.le.trans hi.1.2⟩
  have prev (j : ι) (s : ℝ) (hs : s ∈ Ico 0 u) : f j s < 0 :=
    lt_of_not_ge (fun hm => hs.2.not_le (hmin (mem (sub hs) j hm)))
  have hale (j : ι) : f j u ≤ 0 := by
    have ht' := (hc j u hi.1).mono sub
    rw [ContinuousWithinAt,nhdsWithin_Ico_eq_nhdsLT hp] at ht'
    apply le_of_tendsto ht'
    filter_upwards [Ico_mem_nhdsLT hp] with s hs using (prev j s hs).le
  have he := le_antisymm (hale i) hi.2
  obtain ⟨v,hv,hd⟩ := h u ⟨hp,hi.1.2⟩ i he hale
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' (show u ∉ Ico (0:ℝ) u from fun hu => (lt_irrefl u) hu.2)).mp (hd.mono sub)
  rw [nhdsWithin_Ico_eq_nhdsLT hp] at hlim
  apply hv.not_le
  apply ge_of_tendsto hlim
  filter_upwards [Ico_mem_nhdsLT hp] with s hs
  rw [slope_def_field,he,sub_zero]
  exact (div_pos_of_neg_of_neg (prev i s hs) (sub_neg.mpr hs.2)).le

theorem inward_box {f1 f2 f3 f4 : ℝ → ℝ}
    (h1 : f1 0 < 0) (h2 : f2 0 < 0) (h3 : f3 0 < 0) (h4 : f4 0 < 0)
    (c1 : ContinuousOn f1 (Icc 0 1)) (c2 : ContinuousOn f2 (Icc 0 1))
    (c3 : ContinuousOn f3 (Icc 0 1)) (c4 : ContinuousOn f4 (Icc 0 1))
    (hi : ∀ u ∈ Ioc (0:ℝ) 1, f1 u ≤ 0 → f2 u ≤ 0 → f3 u ≤ 0 → f4 u ≤ 0 →
      (f1 u = 0 → ∃ v < (0:ℝ), HasDerivWithinAt f1 v (Icc 0 1) u) ∧
      (f2 u = 0 → ∃ v < (0:ℝ), HasDerivWithinAt f2 v (Icc 0 1) u) ∧
      (f3 u = 0 → ∃ v < (0:ℝ), HasDerivWithinAt f3 v (Icc 0 1) u) ∧
      (f4 u = 0 → ∃ v < (0:ℝ), HasDerivWithinAt f4 v (Icc 0 1) u)) :
    ∀ u ∈ Icc (0:ℝ) 1, f1 u < 0 ∧ f2 u < 0 ∧ f3 u < 0 ∧ f4 u < 0 := by
  let f : Fin 4 → ℝ → ℝ := ![f1,f2,f3,f4]
  have h0 (i : Fin 4) : f i 0 < 0 := by
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  have hc (i : Fin 4) : ContinuousOn (f i) (Icc 0 1) := by
    fin_cases i
    · exact c1
    · exact c2
    · exact c3
    · exact c4
  have h := inward_all f h0 hc (by
    intro u hu i he hall
    obtain ⟨a,b,c,d⟩ := hi u hu (hall 0) (hall 1) (hall 2) (hall 3)
    fin_cases i
    · exact a he
    · exact b he
    · exact c he
    · exact d he)
  intro u hu
  exact ⟨h u hu 0,h u hu 1,h u hu 2,h u hu 3⟩

end Kasumi.FreeBoundary.Medium.Driven
end
#print axioms Kasumi.FreeBoundary.Medium.Driven.inward_all
#print axioms Kasumi.FreeBoundary.Medium.Driven.inward_box
