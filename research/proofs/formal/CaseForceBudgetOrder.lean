import CaseForceIEEEGrid

/-! Exact bounds for the change of one linear reading under at most
k independent substitutions. No choice of a sorting implementation,
ordering of equal effects, or exact number of substitutions is required. -/
noncomputable section
namespace Kasumi.CaseForce.Budget

variable {ι : Type*} {d : ι → ℝ} {k : ℕ} {P S : Finset ι}

/-- Select up to k positive effects, taking the largest first. -/
structure Largest (d : ι → ℝ) (k : ℕ) (P : Finset ι) : Prop where
  size : P.card ≤ k
  positive : ∀ i ∈ P, 0 < d i
  order : ∀ i ∈ P, ∀ j ∉ P, d j ≤ d i
  slack : P.card < k → ∀ j ∉ P, d j ≤ 0

/-- The same test on negated effects selects the lower extremum. -/
def Smallest (d : ι → ℝ) (k : ℕ) (N : Finset ι) := Largest (fun i => -d i) k N

theorem largest_zero (d : ι → ℝ) : Largest d 0 ∅ := by
  constructor <;> simp

variable [Fintype ι]

/-- One more greedy step. After the positive effects are exhausted,
the old selection is already optimal at the larger budget. -/
theorem extend (h : Largest d k P) :
    ∃ T, P ⊆ T ∧ Largest d (k+1) T := by
  classical
  let pending := Finset.univ.filter (fun j => j ∉ P ∧ 0 < d j)
  by_cases hp : pending.Nonempty
  · obtain ⟨i,hi,hm⟩ := pending.exists_max_image d hp
    obtain ⟨hn,hd⟩ := (Finset.mem_filter.mp hi).2
    have hk : P.card = k :=
      le_antisymm h.size (le_of_not_gt (fun hx => not_le.mpr hd (h.slack hx i hn)))
    have hc : (insert i P).card = k+1 := by
      rw [Finset.card_insert_of_not_mem hn,hk]
    refine ⟨insert i P,Finset.subset_insert _ _,hc.le,?_,?_,fun hx => (hx.ne hc).elim⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hd
      exact h.positive a ha
    · intro a ha b hb
      have hb' : b ∉ P := fun hbp => hb (Finset.mem_insert_of_mem hbp)
      rcases Finset.mem_insert.mp ha with rfl | ha
      · by_cases pos : 0 < d b
        · exact hm b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb',pos⟩)
        exact (le_of_not_gt pos).trans hd.le
      exact h.order a ha b hb'
  refine ⟨P,Finset.Subset.refl _,h.size.trans (Nat.le_succ _),h.positive,h.order,?_⟩
  intro _ j hj
  exact le_of_not_gt fun pos => hp ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,pos⟩⟩

theorem largest_exists (d : ι → ℝ) (k : ℕ) : ∃ P, Largest d k P := by
  induction k with
  | zero => exact ⟨_,largest_zero d⟩
  | succ k ih =>
    obtain ⟨_,h⟩ := ih
    obtain ⟨T,_,hg⟩ := extend h
    exact ⟨T,hg⟩

/-- A one-number upper certificate. Its validity does not require sorting. -/
def envelope (d : ι → ℝ) (k : ℕ) (t : ℝ) :=
  k*t + ∑ i, max (d i-t) 0

theorem weak_bound (d : ι → ℝ) (hs : S.card ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i ∈ S, d i ≤ envelope d k t := by
  calc
    _ ≤ ∑ i ∈ S, (t + max (d i-t) 0) := by
      apply Finset.sum_le_sum
      intro i _
      linarith only [le_max_left (d i-t) (0:ℝ)]
    _ = (S.card:ℝ)*t + ∑ i ∈ S, max (d i-t) 0 := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) ht)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun _ _ _ => le_max_right _ _))

theorem cutoff (h : Largest d k P) :
    ∃ t : ℝ, 0 ≤ t ∧ (∀ i ∈ P, t ≤ d i) ∧ (∀ j ∉ P, d j ≤ t) ∧
      (P.card = k ∨ t = 0) := by
  rcases h.size.eq_or_lt with hk | hk
  · by_cases hp : P.Nonempty
    · obtain ⟨i,hi,hm⟩ := P.exists_min_image d hp
      exact ⟨d i,(h.positive i hi).le,hm,h.order i hi,.inl hk⟩
    refine ⟨∑ i, |d i|,Finset.sum_nonneg (fun _ _ => abs_nonneg _),
      fun i hi => (hp ⟨i,hi⟩).elim,?_,.inl hk⟩
    intro j _
    exact (le_abs_self _).trans (Finset.single_le_sum
      (f := fun i => |d i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
  exact ⟨0,le_rfl,fun i hi => (h.positive i hi).le,h.slack hk,.inr rfl⟩

/-- The cutoff gives equality in the bound, even at k=0 or k larger
than the total number of available entries. -/
theorem exact_cutoff (h : Largest d k P) :
    ∃ t : ℝ, 0 ≤ t ∧ envelope d k t = ∑ i ∈ P, d i := by
  obtain ⟨t,ht,inside,outside,hc⟩ := cutoff h
  have ht' : (P.card:ℝ)*t = k*t := by
    rcases hc with hc | rfl
    · rw [hc]
    simp
  have reduce : ∑ i, max (d i-t) 0 = ∑ i ∈ P, (d i-t) := by
    refine (Finset.sum_subset (Finset.subset_univ P) ?_).symm.trans ?_
    · intro j _ hj
      exact max_eq_right (sub_nonpos.mpr (outside j hj))
    exact Finset.sum_congr rfl fun i hi => max_eq_left (sub_nonneg.mpr (inside i hi))
  refine ⟨t,ht,?_⟩
  rw [envelope,reduce,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,ht']
  ring

theorem maximize (h : Largest d k P) (hs : S.card ≤ k) :
    ∑ i ∈ S, d i ≤ ∑ i ∈ P, d i := by
  obtain ⟨_,ht,he⟩ := exact_cutoff h
  exact (weak_bound d hs ht).trans_eq he

theorem minimize (h : Smallest d k P) (hs : S.card ≤ k) :
    ∑ i ∈ P, d i ≤ ∑ i ∈ S, d i := by
  have hm := maximize h hs
  rw [Finset.sum_neg_distrib,Finset.sum_neg_distrib] at hm
  exact neg_le_neg_iff.mp hm

theorem optimal (h : Largest d k P) :
    IsGreatest {x : ℝ | ∃ S : Finset ι, S.card ≤ k ∧ x = ∑ i ∈ S, d i} (∑ i ∈ P, d i) ∧
    IsLeast {x : ℝ | ∃ t : ℝ, 0 ≤ t ∧ x = envelope d k t} (∑ i ∈ P, d i) := by
  obtain ⟨t,ht,he⟩ := exact_cutoff h
  constructor
  · refine ⟨⟨P,h.size,rfl⟩,?_⟩
    rintro _ ⟨S,hs,rfl⟩
    exact maximize h hs
  refine ⟨⟨t,ht,he.symm⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact weak_bound d h.size hx

end Kasumi.CaseForce.Budget
#print axioms Kasumi.CaseForce.Budget.largest_zero
#print axioms Kasumi.CaseForce.Budget.extend
#print axioms Kasumi.CaseForce.Budget.largest_exists
#print axioms Kasumi.CaseForce.Budget.weak_bound
#print axioms Kasumi.CaseForce.Budget.cutoff
#print axioms Kasumi.CaseForce.Budget.exact_cutoff
#print axioms Kasumi.CaseForce.Budget.maximize
#print axioms Kasumi.CaseForce.Budget.minimize
#print axioms Kasumi.CaseForce.Budget.optimal
