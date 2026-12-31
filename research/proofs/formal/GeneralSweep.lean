import GeneralRecoveryNoisy

/-! A finite separation argument. At a fixed largest width one keeps
every free index and exactly the positive contributions of the other
eligible indices. No sorting assumption or generic-position condition. -/
noncomputable section
namespace Kasumi.General.Recovery
open scoped Classical
open Finset
variable {ι : Type*} [Fintype ι] (pos : ι → Prop) (r b : ι → ℝ) (δ : ℝ)

def eligible (t : ℝ) :=
  univ.filter (fun i => ¬ pos i ∨ r i ≤ t ∧ b i < 2 * r i)

def Sweep : Prop :=
  (∀ i, min (r i) ((∑ j, r j) - r i + δ) ≤ b i) ∧
  ∀ k, (∀ j, ¬ pos j → r j ≤ r k) →
    δ + (∑ i ∈ eligible pos r b (r k), (2 * r i - b i)) ≤ 2 * r k

theorem heaviest (s : Finset ι) (out : ∀ i, i ∉ s → pos i) (t : ℝ)
    (h : ∀ i ∈ s, r i ≤ t) :
    (∑ i ∈ s, (2 * r i - b i)) ≤ ∑ i ∈ eligible pos r b t, (2 * r i - b i) := by
  let f := fun i => 2 * r i - b i
  let a := eligible pos r b t
  have l : (∑ i ∈ s, f i) ≤ ∑ i ∈ s ∩ a, f i := by
    rw [← filter_mem_eq_inter, sum_filter]
    refine sum_le_sum fun i hi => ?_
    split
    · exact le_rfl
    · rename_i hn
      exact sub_nonpos.mpr (le_of_not_gt fun ht =>
        hn (mem_filter.mpr ⟨mem_univ _, Or.inr ⟨h i hi, ht⟩⟩))
  apply l.trans
  apply sum_le_sum_of_subset_of_nonneg inter_subset_right
  intro i ha hx
  have hni : i ∉ s := fun hi => hx (mem_inter.mpr ⟨hi,ha⟩)
  exact sub_nonneg.mpr (((mem_filter.mp ha).2.resolve_left (not_not.mpr (out i hni))).2.le)

theorem sweep_iff (hr : ∀ i, 0 ≤ r i) (floor : δ = 0 ∨ ∃ j, ¬ pos j) :
    Sweep pos r b δ ↔ NoisyBudget pos r b δ := by
  refine and_congr_right fun _ => ?_
  constructor
  · intro hs s ne out
    obtain ⟨k, hk, high⟩ := s.exists_max_image r ne
    have valid : ∀ j, ¬ pos j → r j ≤ r k := by
      intro j hj
      exact high j (by_contra fun he => hj (out j he))
    have cap := hs k valid
    have w := heaviest pos r b s out (r k) high
    rw [sum_sub_distrib, ← mul_sum] at w
    exact ⟨k, hk, by linarith only [cap, w]⟩
  intro hs k hk
  let a := eligible pos r b (r k)
  have keep (i : ι) (h : ¬ pos i) : i ∈ a := mem_filter.mpr ⟨mem_univ i, Or.inl h⟩
  by_cases na : a.Nonempty
  swap
  · have hz : δ = 0 := floor.resolve_right fun ⟨j, hj⟩ => na ⟨j, keep j hj⟩
    rw [show eligible pos r b (r k) = ∅ from not_nonempty_iff_eq_empty.mp na, sum_empty, hz, add_zero]
    exact mul_nonneg zero_le_two (hr k)
  obtain ⟨l, hl, hb⟩ := hs a na (fun i hn => by_contra fun h => hn (keep i h))
  have rwid : r l ≤ r k := ((mem_filter.mp hl).2).elim (hk l) And.left
  rw [sum_sub_distrib, ← mul_sum]
  unfold a at hb
  linarith only [rwid, hb]

theorem sweep_exact [Nonempty ι] (hr : ∀ j, 0 ≤ r j) :
    Sweep pos r b 0 ↔ Universal pos r b := by
  rw [sweep_iff pos r b 0 hr (Or.inl rfl), ← budget_iff pos r b hr]
  simp only [NoisyBudget, Budget, add_zero, zero_add]

theorem full_test [Nonempty ι] (hr : ∀ i, 0 ≤ r i) (hd : 0 ≤ δ) :
    NoisyUniversal pos r b δ ↔ (δ = 0 ∨ ∃ i, ¬ pos i) ∧ Sweep pos r b δ := by
  rw [noisy_universal_iff pos r b δ hr hd]
  exact and_congr_right fun h => (sweep_iff pos r b δ hr h).symm

end Kasumi.General.Recovery
#print axioms Kasumi.General.Recovery.heaviest
#print axioms Kasumi.General.Recovery.sweep_iff
#print axioms Kasumi.General.Recovery.sweep_exact
#print axioms Kasumi.General.Recovery.full_test
