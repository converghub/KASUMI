import GeneralRecoveryExtreme

/-!
Heterogeneous budgets. The tests use only the input and output tolerances
and the sign mask. No enumeration of possible states is needed.
-/
noncomputable section
namespace Kasumi.General.Recovery
open scoped Classical
open Finset

variable {X Y ι : Type*} [Fintype ι]

/-- The second test is cheapest at an index of largest input tolerance in s.
Only subsets containing every sign-unrestricted coordinate are tested. -/
def NoisyBudget (pos : ι → Prop) (r b : ι → ℝ) (δ : ℝ) : Prop :=
  (∀ i, min (r i) ((∑ j, r j) - r i + δ) ≤ b i) ∧
    ∀ s : Finset ι, s.Nonempty → (∀ i, i ∉ s → pos i) →
      ∃ k ∈ s, δ + 2 * ((∑ i ∈ s, r i) - r k) ≤ ∑ i ∈ s, b i

def Budget (pos : ι → Prop) (r b : ι → ℝ) : Prop :=
  (∀ i, min (r i) ((∑ j, r j) - r i) ≤ b i) ∧
    ∀ s : Finset ι, s.Nonempty → (∀ i, i ∉ s → pos i) →
      ∃ k ∈ s, 2 * ((∑ i ∈ s, r i) - r k) ≤ ∑ i ∈ s, b i

theorem zero_budget (pos : ι → Prop) (r b : ι → ℝ) :
    NoisyBudget pos r b 0 ↔ Budget pos r b := by
  simp only [NoisyBudget, Budget, add_zero, zero_add]

/-- The difference in one coordinate cannot exceed the variation of the
remaining entries plus the variation allowed in the total. -/
theorem noisy_narrow (v w r : ι → ℝ) (δ : ℝ)
    (ht : |(∑ i, v i) - ∑ i, w i| ≤ 2 * δ)
    (hd : ∀ i, |v i - w i| ≤ 2 * r i) (i : ι) :
    |v i - w i| ≤ 2 * min (r i) ((∑ j, r j) - r i + δ) := by
  rw [mul_min_of_nonneg _ _ zero_le_two]
  refine le_min (hd i) ?_
  let s := univ.erase i
  have he : (∑ j ∈ s, (v j - w j)) + (v i - w i) = (∑ j, v j) - ∑ j, w j := by
    rw [← Finset.sum_sub_distrib]
    exact univ.sum_erase_add (fun j => v j - w j) (mem_univ i)
  have hr : ∑ j ∈ s, r j = (∑ j, r j) - r i :=
    eq_sub_of_add_eq (univ.sum_erase_add r (mem_univ i))
  have h := (Finset.abs_sum_le_sum_abs (fun j => v j - w j) s).trans
    (Finset.sum_le_sum fun j _ => hd j)
  rw [← Finset.mul_sum, hr] at h
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp h, abs_le.mp ht, he]

/-- A prescribed sum reduces the uncertainty of an outlying coordinate. -/
theorem narrow (v w r : ι → ℝ) (eq : ∑ i, v i = ∑ i, w i)
    (hd : ∀ i, |v i - w i| ≤ 2 * r i) (i : ι) :
    |v i - w i| ≤ 2 * min (r i) ((∑ j, r j) - r i) := by
  simpa only [add_zero] using noisy_narrow v w r 0 (by rw [eq]; simp) hd i

omit [Fintype ι] in
theorem compare_sum (s : Finset ι) (v w r : ι → ℝ) (k : ι) (hk : k ∈ s)
    (eq : v k = w k) (hd : ∀ i, v i - w i ≤ 2 * r i) :
    (∑ i ∈ s, v i) ≤ (∑ i ∈ s, w i) + 2 * ((∑ i ∈ s, r i) - r k) := by
  have h (i : ι) : v i - w i ≤ 2 * r i - if k = i then 2 * r k else 0 := by
    by_cases hki : k = i
    · subst i
      simp [eq]
    rw [if_neg hki, sub_zero]
    exact hd i
  have hs := Finset.sum_le_sum (s := s) fun i _ => h i
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq s k (fun _ => 2 * r k), if_pos hk] at hs
  linarith only [hs]

/-- Retain all unmasked entries. Discard a masked entry only when its
lower bound has been clipped to zero. -/
theorem active_set (pos : ι → Prop) (v b : ι → ℝ) :
    ∃ s : Finset ι, (∀ i, i ∉ s → pos i) ∧
      ∑ i, clipped pos v b i = (∑ i ∈ s, v i) - ∑ i ∈ s, b i := by
  let p (i : ι) := ¬pos i ∨ b i ≤ v i
  refine ⟨univ.filter p, ?_, ?_⟩
  · intro i hi
    by_contra hn
    exact hi (mem_filter.mpr ⟨mem_univ i, Or.inl hn⟩)
  rw [← Finset.sum_sub_distrib, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hp : pos i
  · by_cases hb : b i ≤ v i
    · simp [clipped, hp, p, hb, max_eq_right (sub_nonneg.mpr hb)]
    · simp [clipped, hp, p, hb, max_eq_left (sub_nonpos.mpr (le_of_not_ge hb))]
  simp [clipped,hp,p]

variable [Nonempty ι]

/-- The finite inequalities suffice simultaneously for every solution
class and report relation with the given diameter bounds. -/
theorem noisy_protect_with_floor (ok : X → Y → Prop) (target : X → ι → ℝ)
    (total : Y → ℝ) (pos : ι → Prop) (r b : ι → ℝ) (δ : ℝ)
    (ht : ∀ x y, ok x y → |(∑ i, target x i) - total y| ≤ δ)
    (hs : ∀ x y, ok x y → ∀ i, pos i → 0 ≤ target x i)
    (hd : ∀ x z y, ok x y → ok z y → ∀ i, |target x i - target z i| ≤ 2 * r i)
    (floor : ∀ x y, ok x y → (∀ i, pos i) → 0 ≤ total y)
    (cost : NoisyBudget pos r b δ) :
    Guarded ok target total pos b := by
  rw [guarded_iff _ _ _ _ _ hs]
  constructor
  · intro x z y hx hz i
    have gap : |(∑ i, target x i) - ∑ i, target z i| ≤ 2 * δ := by
      apply abs_le.mpr
      constructor <;> linarith only [abs_le.mp (ht _ y hx), abs_le.mp (ht _ y hz)]
    have h := noisy_narrow (target x) (target z) r δ gap (hd x z y hx hz) i
    exact h.trans (mul_le_mul_of_nonneg_left (cost.1 i) zero_le_two)
  intro y xs hxs
  let v (i : ι) := target (xs i) i
  constructor
  · obtain ⟨s, outside, eq⟩ := active_set pos v b
    have reference (k : ι) : (∑ i ∈ s, target (xs k) i) ≤ total y + δ := by
      apply (Finset.sum_le_sum_of_subset_of_nonneg (s.subset_univ)
        fun i _ hi => hs _ y (hxs k) i (outside i hi)).trans
      linarith only [abs_le.mp (ht _ y (hxs k))]
    have hl : (∑ i ∈ s, v i) - (∑ i ∈ s, b i) ≤ total y := by
      by_cases ne : s.Nonempty
      · obtain ⟨k, hk, hc⟩ := cost.2 s ne outside
        have bound := compare_sum s v (target (xs k)) r k hk rfl
          (fun i => (abs_le.mp (hd _ _ y (hxs i) (hxs k) i)).2)
        linarith only [hc, bound, reference k]
      rw [Finset.not_nonempty_iff_eq_empty.mp ne] at outside ⊢
      simpa using floor _ y (hxs (Classical.arbitrary ι)) (fun i => outside i (by simp))
    have he (i : ι) : clipped pos (target (xs i)) b i = clipped pos v b i := rfl
    simp_rw [he]
    exact eq.trans_le hl
  obtain ⟨k, hk, hc⟩ := cost.2 univ Finset.univ_nonempty
    (fun i hi => (hi (mem_univ i)).elim)
  have bound := compare_sum univ (target (xs k)) v r k hk rfl
    (fun i => (abs_le.mp (hd _ _ y (hxs k) (hxs i) i)).2)
  change total y ≤ ∑ i, (v i + b i)
  rw [Finset.sum_add_distrib]
  linarith only [bound, hc, abs_le.mp (ht _ y (hxs k))]

/-- At least one signed coordinate allows even a negative measured total. -/
theorem noisy_protect (ok : X → Y → Prop) (target : X → ι → ℝ)
    (total : Y → ℝ) (pos : ι → Prop) (r b : ι → ℝ) (δ : ℝ)
    (ht : ∀ x y, ok x y → |(∑ i, target x i) - total y| ≤ δ)
    (hs : ∀ x y, ok x y → ∀ i, pos i → 0 ≤ target x i)
    (hd : ∀ x z y, ok x y → ok z y → ∀ i, |target x i - target z i| ≤ 2 * r i)
    (free : ∃ i, ¬pos i)
    (cost : NoisyBudget pos r b δ) :
    Guarded ok target total pos b := by
  apply noisy_protect_with_floor ok target total pos r b δ ht hs hd _ cost
  obtain ⟨i, hi⟩ := free
  exact fun _ _ _ h => (hi (h i)).elim

/-- Exact totals also permit the all-nonnegative case. -/
theorem protect (ok : X → Y → Prop) (target : X → ι → ℝ)
    (total : Y → ℝ) (pos : ι → Prop) (r b : ι → ℝ)
    (ht : ∀ x y, ok x y → ∑ i, target x i = total y)
    (hs : ∀ x y, ok x y → ∀ i, pos i → 0 ≤ target x i)
    (hd : ∀ x z y, ok x y → ok z y → ∀ i, |target x i - target z i| ≤ 2 * r i)
    (cost : Budget pos r b) :
    Guarded ok target total pos b := by
  apply noisy_protect_with_floor ok target total pos r b 0 _ hs hd _ ((zero_budget _ _ _).mpr cost)
  · intro x y hx
    rw [ht _ _ hx, sub_self, abs_zero]
  intro x y hx hp
  rw [← ht x y hx]
  exact Finset.sum_nonneg fun i _ => hs x y hx i (hp i)

end Kasumi.General.Recovery
#print axioms Kasumi.General.Recovery.zero_budget
#print axioms Kasumi.General.Recovery.noisy_narrow
#print axioms Kasumi.General.Recovery.narrow
#print axioms Kasumi.General.Recovery.compare_sum
#print axioms Kasumi.General.Recovery.active_set
#print axioms Kasumi.General.Recovery.noisy_protect_with_floor
#print axioms Kasumi.General.Recovery.noisy_protect
#print axioms Kasumi.General.Recovery.protect
