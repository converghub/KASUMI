import ImpactPriceFree

/-! A finite determinant test for strict feasibility with two positive
prices. For a common shift of the observed costs, each active test yields
one upper bound. The least such bound is exact whenever the list is
nonempty. Both sign rows have zero mass in its denominator. -/

namespace Kasumi.Impact.Envelope.Price
open Finset

variable {ι : Type*}

/-- The extra rows indexed by false and true impose P > 0 and T > 0. -/
def xRows (a : ι → ℝ) : ι ⊕ Bool → ℝ := Sum.elim a (fun q => if q then 0 else 1)

def yRows (b : ι → ℝ) : ι ⊕ Bool → ℝ := Sum.elim b (fun q => if q then 1 else 0)

/-- The sign rows carry neither observed cost nor weight in a common shift. -/
def costRows (c : ι → ℝ) : ι ⊕ Bool → ℝ := Sum.elim c (fun _ => 0)

/-- Exactly three finite tests suffice, on ordered singles, pairs and triples
of the given rows augmented by the two coordinate directions. -/
theorem determinant_iff [Fintype ι] (a b c : ι → ℝ) :
    (∃ P T : ℝ, 0 < P ∧ 0 < T ∧ ∀ i, 0 < c i + P * a i + T * b i) ↔
    Checks (xRows a) (yRows b) (costRows c) := by
  rw [← free_iff]
  constructor
  · rintro ⟨P,T,hP,hT,h⟩
    refine ⟨P,T,?_⟩
    rintro (i | q)
    · exact h i
    cases q <;> simp [costRows, xRows, yRows, hP, hT]
  rintro ⟨P,T,h⟩
  refine ⟨P,T,?_,?_,fun i => h (.inl i)⟩
  · simpa [costRows, xRows, yRows] using h (.inr false)
  simpa [costRows, xRows, yRows] using h (.inr true)

/-- A finite enumeration that allows repetitions, with no quotient by symmetry. -/
abbrev Index (ι : Type*) := ι ⊕ ((ι × ι) ⊕ (ι × ι × ι))

/-- The activating conditions depend only on the slopes. -/
def Active (a b : ι → ℝ) : Index ι → Prop
  | .inl i => a i = 0 ∧ b i = 0
  | .inr (.inl (i,j)) => det a b i j = 0 ∧ dot a b i j < 0
  | .inr (.inr (i,j,k)) => 0 < det a b j k ∧ 0 < det a b k i ∧ 0 < det a b i j

/-- Apply the coefficient vector of the chosen test to any cost column. -/
def value (a b c : ι → ℝ) : Index ι → ℝ
  | .inl i => c i
  | .inr (.inl (i,j)) => -dot a b i j * c i + dot a b i i * c j
  | .inr (.inr (i,j,k)) => det a b j k * c i + det a b k i * c j + det a b i j * c k

theorem checks_iff (a b c : ι → ℝ) :
    Checks a b c ↔ ∀ t, Active a b t → 0 < value a b c t := by
  constructor
  · intro h
    rintro (i | (⟨i,j⟩ | ⟨i,j,k⟩)) ht
    · exact h.1 i ht.1 ht.2
    · exact h.2.1 i j ht.1 ht.2
    exact h.2.2 i j k ht.1 ht.2.1 ht.2.2
  intro h
  exact ⟨fun i hi hj => h (.inl i) ⟨hi,hj⟩,
    fun i j hd hs => h (.inr (.inl (i,j))) ⟨hd,hs⟩,
    fun i j k hi hj hk => h (.inr (.inr (i,j,k))) ⟨hi,hj,hk⟩⟩

/-- Every active test has positive mass on original rows. This follows
by feasibility for the constant observed cost one. -/
theorem mass_pos [Fintype ι] (a b : ι → ℝ) (t : Index (ι ⊕ Bool))
    (ht : Active (xRows a) (yRows b) t) :
    0 < value (xRows a) (yRows b) (costRows (fun _ : ι => 1)) t := by
  have h := (positive_dual a b (fun _ => 1)).mpr (fun _ _ hm _ _ => by
    simp only [mul_one, hm, zero_lt_one])
  exact (checks_iff _ _ _).mp ((determinant_iff a b _).mp h) t ht

theorem shift_value (a b : ι ⊕ Bool → ℝ) (c : ι → ℝ) (u : ℝ) (t : Index (ι ⊕ Bool)) :
    value a b (costRows (fun i => c i - u)) t =
      value a b (costRows c) t - u * value a b (costRows (fun _ : ι => 1)) t := by
  have he (i : ι ⊕ Bool) : costRows (fun j => c j - u) i =
      costRows c i - u * costRows (fun _ : ι => 1) i := by
    cases i <;> simp [costRows]
  rcases t with i | (⟨i,j⟩ | ⟨i,j,k⟩) <;> simp only [value, he] <;> ring

variable [Fintype ι]

/-- Each active test contributes its weighted observed cost divided by the
total weight on original rows. Inactive tests are discarded before division. -/
noncomputable def cutoffs (a b c : ι → ℝ) : Finset ℝ := by
  classical
  exact (univ.filter (Active (xRows a) (yRows b))).image fun t =>
    value (xRows a) (yRows b) (costRows c) t /
      value (xRows a) (yRows b) (costRows (fun _ : ι => 1)) t

/-- Exact number of ordered tests before filtering, with both sign rows. -/
theorem test_count (ι : Type*) [Fintype ι] :
    Fintype.card (Index (ι ⊕ Bool)) =
      (Fintype.card ι + 2) + (Fintype.card ι + 2) ^ 2 + (Fintype.card ι + 2) ^ 3 := by
  simp only [Index, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  ring

theorem cutoff_count (a b c : ι → ℝ) :
    (cutoffs a b c).card ≤
      (Fintype.card ι + 2) + (Fintype.card ι + 2) ^ 2 + (Fintype.card ι + 2) ^ 3 := by
  classical
  unfold cutoffs
  refine le_trans card_image_le (le_trans (card_filter_le _ _) ?_)
  rw [card_univ, test_count]

/-- Strict shifted feasibility is equivalent to lying below all finite
cutoffs. Equality to even one of them fails the strict test. -/
theorem threshold_iff (a b c : ι → ℝ) (u : ℝ) :
    (∃ P T : ℝ, 0 < P ∧ 0 < T ∧ ∀ i, 0 < c i - u + P * a i + T * b i) ↔
    ∀ r ∈ cutoffs a b c, u < r := by
  classical
  refine (determinant_iff a b (fun i => c i - u)).trans ?_
  unfold cutoffs
  rw [checks_iff, forall_mem_image]
  constructor
  · intro h t ht
    have ht' := (mem_filter.mp ht).2
    have hp := h t ht'
    rw [shift_value] at hp
    exact (lt_div_iff₀ (mass_pos a b t ht')).mpr (sub_pos.mp hp)
  intro h t ht
  rw [shift_value]
  exact sub_pos.mpr ((lt_div_iff₀ (mass_pos a b t ht)).mp
    (h (mem_filter.mpr ⟨mem_univ t, ht⟩)))

/-- With no active test there is no finite upper bound on the common shift. -/
theorem empty_iff (a b c : ι → ℝ) :
    cutoffs a b c = ∅ ↔
    ∀ u : ℝ, ∃ P T : ℝ, 0 < P ∧ 0 < T ∧ ∀ i, 0 < c i - u + P * a i + T * b i := by
  constructor
  · intro he u
    rw [threshold_iff, he]
    simp
  intro h
  by_contra hn
  obtain ⟨r,hr⟩ := nonempty_iff_ne_empty.mpr hn
  exact (lt_irrefl r) ((threshold_iff a b c r).mp (h r) r hr)

theorem threshold_min_iff (a b c : ι → ℝ) (u : ℝ) (hn : (cutoffs a b c).Nonempty) :
    (∃ P T : ℝ, 0 < P ∧ 0 < T ∧ ∀ i, 0 < c i - u + P * a i + T * b i) ↔
    u < (cutoffs a b c).min' hn := by
  rw [threshold_iff, lt_min'_iff]

/-- The least cutoff is exactly the supremum of feasible shifts. -/
theorem threshold_sup (a b c : ι → ℝ) (hn : (cutoffs a b c).Nonempty) :
    sSup {u : ℝ | ∃ P T : ℝ, 0 < P ∧ 0 < T ∧ ∀ i, 0 < c i - u + P * a i + T * b i} =
      (cutoffs a b c).min' hn := by
  have he : {u : ℝ | ∃ P T : ℝ, 0 < P ∧ 0 < T ∧ ∀ i, 0 < c i - u + P * a i + T * b i} =
      Set.Iio ((cutoffs a b c).min' hn) :=
    Set.ext fun u => threshold_min_iff a b c u hn
  rw [he, csSup_Iio]

end Kasumi.Impact.Envelope.Price

#print axioms Kasumi.Impact.Envelope.Price.determinant_iff
#print axioms Kasumi.Impact.Envelope.Price.checks_iff
#print axioms Kasumi.Impact.Envelope.Price.mass_pos
#print axioms Kasumi.Impact.Envelope.Price.shift_value
#print axioms Kasumi.Impact.Envelope.Price.test_count
#print axioms Kasumi.Impact.Envelope.Price.cutoff_count
#print axioms Kasumi.Impact.Envelope.Price.threshold_iff
#print axioms Kasumi.Impact.Envelope.Price.empty_iff
#print axioms Kasumi.Impact.Envelope.Price.threshold_min_iff
#print axioms Kasumi.Impact.Envelope.Price.threshold_sup
