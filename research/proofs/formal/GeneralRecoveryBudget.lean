import GeneralRecoveryProtect

/-!
Necessity of every budget inequality. It suffices to test the sections of
one nonnegative box by a prescribed total, even when only some coordinates of
the estimate are sign restricted. These sections are abstract candidate sets.
No assertion of physical realizability for a given material is involved.
-/
noncomputable section
namespace Kasumi.General.Recovery
open scoped Classical
open Finset

variable {ι : Type*} [Fintype ι]

/-- A guarantee must work for every possible set of candidate vectors
sharing the report. Neither closedness nor convexity is required. -/
def Universal (pos : ι → Prop) (r b : ι → ℝ) : Prop :=
  ∀ (t : ℝ) (V : Set (ι → ℝ)),
    (∀ v ∈ V, ∑ i, v i = t) →
    (∀ v ∈ V, ∀ i, pos i → 0 ≤ v i) →
    (∀ v ∈ V, ∀ w ∈ V, ∀ i, |v i - w i| ≤ 2 * r i) →
    ∃ a : ι → ℝ, ∑ i, a i = t ∧
      ∀ v ∈ V, ∀ i, |a i - v i| ≤ b i ∧ (pos i → 0 ≤ a i)

def Sections (pos : ι → Prop) (r b : ι → ℝ) : Prop :=
  ∀ t : ℝ, ∃ a : ι → ℝ, ∑ i, a i = t ∧
    ∀ v : ι → ℝ, (∑ i, v i) = t → (∀ i, 0 ≤ v i ∧ v i ≤ 2 * r i) →
      ∀ i, |a i - v i| ≤ b i ∧ (pos i → 0 ≤ a i)

/-- A slab within the input box. The estimate balances the reported
centre t even if no compatible vector has precisely that total. -/
def NoisySections (pos : ι → Prop) (r b : ι → ℝ) (δ : ℝ) : Prop :=
  ∀ t : ℝ, ∃ a : ι → ℝ, ∑ i, a i = t ∧
    ∀ v : ι → ℝ, |(∑ i, v i) - t| ≤ δ → (∀ i, 0 ≤ v i ∧ v i ≤ 2 * r i) →
      ∀ i, |a i - v i| ≤ b i ∧ (pos i → 0 ≤ a i)

theorem zero_sections (pos : ι → Prop) (r b : ι → ℝ) :
    NoisySections pos r b 0 ↔ Sections pos r b := by
  simp only [NoisySections, Sections, abs_nonpos_iff, sub_eq_zero]

/-- The observed total t need only agree with the unknown truth to δ.
The output must still sum to t without any slack. -/
def NoisyUniversal (pos : ι → Prop) (r b : ι → ℝ) (δ : ℝ) : Prop :=
  ∀ (t : ℝ) (V : Set (ι → ℝ)),
    (∀ v ∈ V, |(∑ i, v i) - t| ≤ δ) →
    (∀ v ∈ V, ∀ i, pos i → 0 ≤ v i) →
    (∀ v ∈ V, ∀ w ∈ V, ∀ i, |v i - w i| ≤ 2 * r i) →
    ∃ a : ι → ℝ, ∑ i, a i = t ∧
      ∀ v ∈ V, ∀ i, |a i - v i| ≤ b i ∧ (pos i → 0 ≤ a i)

theorem zero_universal (pos : ι → Prop) (r b : ι → ℝ) :
    NoisyUniversal pos r b 0 ↔ Universal pos r b := by
  simp only [NoisyUniversal, Universal, abs_nonpos_iff, sub_eq_zero]

theorem noisy_universal_of_budget [Nonempty ι] (pos : ι → Prop) (r b : ι → ℝ) (δ : ℝ)
    (free : ∃ i, ¬pos i) (cost : NoisyBudget pos r b δ) : NoisyUniversal pos r b δ := by
  intro t V ht hs hd
  obtain ⟨g, hg, hb⟩ := noisy_protect (fun v (_ : Unit) => v ∈ V) id (fun _ => t) pos r b δ
    (fun v _ hv => ht v hv) (fun v _ hv => hs v hv)
    (fun v w _ hv hw => hd v hv w hw) free cost
  exact ⟨g (), hg (), fun v hv => hb v () hv⟩

theorem noisy_sections_of_universal (pos : ι → Prop) (r b : ι → ℝ) (δ : ℝ)
    (h : NoisyUniversal pos r b δ) : NoisySections pos r b δ := by
  intro t
  let V := {v : ι → ℝ | |(∑ i, v i) - t| ≤ δ ∧ ∀ i, 0 ≤ v i ∧ v i ≤ 2 * r i}
  have hd (v : ι → ℝ) (hv : v ∈ V) (w : ι → ℝ) (hw : w ∈ V) (i : ι) :
      |v i - w i| ≤ 2 * r i := by
    rw [abs_le]
    constructor <;> linarith only [hv.2 i, hw.2 i]
  obtain ⟨a, ha, hb⟩ := h t V (fun _ hv => hv.1) (fun _ hv i _ => (hv.2 i).1) hd
  exact ⟨a, ha, fun v he hv => hb v ⟨he,hv⟩⟩

theorem universal_of_budget [Nonempty ι] (pos : ι → Prop) (r b : ι → ℝ)
    (cost : Budget pos r b) : Universal pos r b := by
  intro t V ht hs hd
  obtain ⟨g, hg, hb⟩ := protect (fun v (_ : Unit) => v ∈ V) id (fun _ => t) pos r b
    (fun v _ hv => ht v hv) (fun v _ hv => hs v hv)
    (fun v w _ hv hw => hd v hv w hw) cost
  exact ⟨g (), hg (), fun v hv => hb v () hv⟩

theorem sections_of_universal (pos : ι → Prop) (r b : ι → ℝ)
    (h : Universal pos r b) : Sections pos r b :=
  (zero_sections _ _ _).mp
    (noisy_sections_of_universal pos r b 0 ((zero_universal _ _ _).mpr h))

/-- Place 2q at i in one state, and 2 min(q,R) away from i in another.
The midpoint of their totals is compatible with both. Interpolation handles
vanishing capacity and a one-coordinate index type. -/
theorem noisy_pair_obstruction (pos : ι → Prop) (r b : ι → ℝ) (δ : ℝ)
    (hr : ∀ i, 0 ≤ r i) (hδ : 0 ≤ δ) (h : NoisySections pos r b δ) (i : ι) :
    min (r i) ((∑ j, r j) - r i + δ) ≤ b i := by
  let R := (∑ j, r j) - r i
  have hR : 0 ≤ R := sub_nonneg.mpr
    (Finset.single_le_sum (f := r) (fun j _ => hr j) (mem_univ i))
  let q := min (r i) (R + δ)
  have hq : 0 ≤ q := le_min (hr i) (add_nonneg hR hδ)
  let u (j : ι) := 2 * (r j - if i = j then r i else 0)
  have hu (j : ι) : 0 ≤ u j ∧ u j ≤ 2 * r j := by
    by_cases he : i = j
    · subst j
      simp only [u, if_true, sub_self, mul_zero]
      exact ⟨le_rfl, mul_nonneg zero_le_two (hr i)⟩
    simp only [u, if_neg he, sub_zero]
    exact ⟨mul_nonneg zero_le_two (hr j), le_rfl⟩
  have su : ∑ j, u j = 2 * R := by
    unfold u
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Fintype.sum_ite_eq i (fun _ => r i)]
  let q' := min q R
  have hq' : 0 ≤ q' := le_min hq hR
  have lo : ∑ _ : ι, (0 : ℝ) ≤ 2 * q' := by
    rw [Finset.sum_const_zero]
    exact mul_nonneg zero_le_two hq'
  have hi : 2 * q' ≤ ∑ j, u j := by
    rw [su]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two
  obtain ⟨w, hw, wbound⟩ := fit_sum (fun _ => 0) u _ (fun j => (hu j).1) lo hi
  have wi : w i = 0 :=
    le_antisymm ((wbound i).2.trans_eq (by simp [u])) (wbound i).1
  let v (j : ι) := if i = j then 2 * q else 0
  have hv : ∑ j, v j = 2 * q := Fintype.sum_ite_eq i (fun _ => 2 * q)
  have vb (j : ι) : 0 ≤ v j ∧ v j ≤ 2 * r j := by
    by_cases he : i = j
    · subst j
      rw [show v i = 2*q by simp [v]]
      exact ⟨mul_nonneg zero_le_two hq, mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two⟩
    rw [show v j = 0 from if_neg he]
    exact ⟨le_rfl, mul_nonneg zero_le_two (hr j)⟩
  have gap : q - δ ≤ q' := le_min (sub_le_self _ hδ)
    (sub_le_iff_le_add.mpr (min_le_right _ _))
  have top : q' ≤ q := min_le_left _ _
  have vh : |(∑ j, v j) - (q + q')| ≤ δ := by
    rw [hv, abs_le]
    constructor <;> linarith only [gap, top, hδ]
  have wh : |(∑ j, w j) - (q + q')| ≤ δ := by
    rw [hw, abs_le]
    constructor <;> linarith only [gap, top, hδ]
  obtain ⟨a, _, ha⟩ := h (q + q')
  have left := (abs_le.mp (ha v vh vb i).1).1
  have right := (abs_le.mp (ha w wh
    (fun j => ⟨(wbound j).1, (wbound j).2.trans (hu j).2⟩) i).1).2
  rw [show v i = 2*q by simp [v]] at left
  rw [wi] at right
  change q ≤ b i
  linarith only [left,right]

/-- At report 2rₖ−δ and true total 2rₖ every i in s can attain 2rᵢ. Assign the remaining
amount to a maximizing k. A sign restriction outside s prevents a
balancing estimate from borrowing negative mass there. -/
theorem noisy_subset_obstruction (pos : ι → Prop) (r b : ι → ℝ) (δ : ℝ)
    (hr : ∀ i, 0 ≤ r i) (hδ : 0 ≤ δ)
    (h : NoisySections pos r b δ)
    (s : Finset ι) (ne : s.Nonempty) (outside : ∀ i, i ∉ s → pos i) :
    ∃ k ∈ s, δ + 2 * ((∑ i ∈ s, r i) - r k) ≤ ∑ i ∈ s, b i := by
  obtain ⟨k, hk, hm⟩ := s.exists_max_image r ne
  obtain ⟨a, ha, hb⟩ := h (2 * r k - δ)
  have reach (i : ι) (hi : i ∈ s) :
      2 * r i ≤ a i + b i ∧ ∀ j, pos j → 0 ≤ a j := by
    let v (j : ι) := (if i = j then 2 * r i else 0) +
      if k = j then 2 * (r k - r i) else 0
    have hv : ∑ j, v j = 2 * r k := by
      unfold v
      rw [Finset.sum_add_distrib, Fintype.sum_ite_eq i (fun _ => 2 * r i),
        Fintype.sum_ite_eq k (fun _ => 2 * (r k - r i))]
      linarith
    have hv' : v i = 2 * r i := by
      by_cases he : k = i <;> simp [v,he]
    have bound (j : ι) : 0 ≤ v j ∧ v j ≤ 2 * r j := by
      by_cases he : i = j
      · subst j
        rw [hv']
        exact ⟨mul_nonneg zero_le_two (hr i), le_rfl⟩
      by_cases hk' : k = j
      · subst j
        simp only [v, if_neg he, if_true, zero_add]
        constructor <;> linarith only [hr i, hm i hi]
      simp only [v, if_neg he, if_neg hk', zero_add]
      exact ⟨le_rfl, mul_nonneg zero_le_two (hr j)⟩
    have vh : |(∑ j, v j) - (2 * r k - δ)| ≤ δ := by
      rw [hv, sub_sub_cancel, abs_of_nonneg hδ]
    have lo := (abs_le.mp (hb v vh bound i).1).1
    rw [hv'] at lo
    exact ⟨by linarith only [lo], fun j => (hb v vh bound j).2⟩
  have lower := Finset.sum_le_sum (s := s) fun i hi => (reach i hi).1
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at lower
  have upper : ∑ i ∈ s, a i ≤ 2 * r k - δ :=
    (Finset.sum_le_sum_of_subset_of_nonneg (s.subset_univ)
      fun i _ hi => (reach k hk).2 i (outside i hi)).trans_eq ha
  exact ⟨k, hk, by linarith only [lower,upper]⟩

theorem noisy_budget_of_sections (pos : ι → Prop) (r b : ι → ℝ) (δ : ℝ)
    (hr : ∀ i, 0 ≤ r i) (hδ : 0 ≤ δ) (h : NoisySections pos r b δ) :
    NoisyBudget pos r b δ :=
  ⟨noisy_pair_obstruction pos r b δ hr hδ h, noisy_subset_obstruction pos r b δ hr hδ h⟩

theorem pair_obstruction (pos : ι → Prop) (r b : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (h : Sections pos r b) (i : ι) : min (r i) ((∑ j, r j) - r i) ≤ b i := by
  simpa only [add_zero] using
    noisy_pair_obstruction pos r b 0 hr le_rfl ((zero_sections _ _ _).mpr h) i

theorem subset_obstruction (pos : ι → Prop) (r b : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (h : Sections pos r b) (s : Finset ι) (ne : s.Nonempty) (outside : ∀ i, i ∉ s → pos i) :
    ∃ k ∈ s, 2 * ((∑ i ∈ s, r i) - r k) ≤ ∑ i ∈ s, b i := by
  simpa only [zero_add] using
    noisy_subset_obstruction pos r b 0 hr le_rfl ((zero_sections _ _ _).mpr h) s ne outside

theorem budget_of_sections (pos : ι → Prop) (r b : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (h : Sections pos r b) : Budget pos r b :=
  ⟨pair_obstruction pos r b hr h, subset_obstruction pos r b hr h⟩

theorem budget_iff [Nonempty ι] (pos : ι → Prop) (r b : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    Budget pos r b ↔ Universal pos r b :=
  ⟨universal_of_budget pos r b,
    fun h => budget_of_sections pos r b hr (sections_of_universal pos r b h)⟩

theorem sections_iff [Nonempty ι] (pos : ι → Prop) (r b : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    Sections pos r b ↔ Universal pos r b :=
  ⟨fun h => universal_of_budget pos r b (budget_of_sections pos r b hr h),
    sections_of_universal pos r b⟩

end Kasumi.General.Recovery
#print axioms Kasumi.General.Recovery.zero_sections
#print axioms Kasumi.General.Recovery.zero_universal
#print axioms Kasumi.General.Recovery.noisy_universal_of_budget
#print axioms Kasumi.General.Recovery.noisy_sections_of_universal
#print axioms Kasumi.General.Recovery.universal_of_budget
#print axioms Kasumi.General.Recovery.sections_of_universal
#print axioms Kasumi.General.Recovery.noisy_pair_obstruction
#print axioms Kasumi.General.Recovery.noisy_subset_obstruction
#print axioms Kasumi.General.Recovery.noisy_budget_of_sections
#print axioms Kasumi.General.Recovery.pair_obstruction
#print axioms Kasumi.General.Recovery.subset_obstruction
#print axioms Kasumi.General.Recovery.budget_of_sections
#print axioms Kasumi.General.Recovery.budget_iff
#print axioms Kasumi.General.Recovery.sections_iff
