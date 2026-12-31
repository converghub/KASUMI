import GeneralSweep
import GeneralHeat

/-! Sharp equal-width budgets. For large error in the total, the binding
set may consist of the signed entries alone. -/
noncomputable section
namespace Kasumi.General.Recovery
open scoped Classical
open Finset

variable {ι : Type*} [Fintype ι] (pos : ι → Prop) (r b δ : ℝ)

def signed (pos : ι → Prop) := univ.filter (fun i => ¬ pos i)

def line (n : ℕ) (r b δ : ℝ) : Prop :=
  δ + 2 * (n * r - r) ≤ n * b

theorem endpoints (free : ∃ j, ¬ pos j) (hr : 0 ≤ r) (hd : 0 ≤ δ) :
    NoisyBudget pos (fun _ => r) (fun _ => b) δ ↔
      line (signed pos).card r b δ ∧ line (Fintype.card ι) r b δ := by
  obtain ⟨j,hj⟩ := free
  have sub (s : Finset ι) : (∀ i, i ∉ s → pos i) ↔ signed pos ⊆ s := by
    constructor
    · intro h i hi
      exact by_contra fun hn => (mem_filter.mp hi).2 (h i hn)
    · intro h i hi
      exact by_contra fun hn => hi (h (mem_filter.mpr ⟨mem_univ _, hn⟩))
  have hj' : j ∈ signed pos := mem_filter.mpr ⟨mem_univ _,hj⟩
  constructor
  · intro h
    obtain ⟨_,_,a⟩ := h.2 (signed pos) ⟨_,hj'⟩ ((sub _).mpr (Subset.refl _))
    obtain ⟨_,_,z⟩ := h.2 univ ⟨j,mem_univ _⟩ ((sub _).mpr (subset_univ _))
    simpa only [sum_const, nsmul_eq_mul, card_univ, line] using And.intro a z
  rintro ⟨h₁,h₂⟩
  unfold line at h₁ h₂
  constructor
  · intro i
    rw [sum_const, card_univ, nsmul_eq_mul]
    have hn : 1 ≤ (Fintype.card ι : ℝ) := by
      have : Nonempty ι := ⟨i⟩
      exact_mod_cast Fintype.card_pos (α := ι)
    by_cases e : (Fintype.card ι : ℝ) = 1
    · rw [e, one_mul, sub_self, zero_add]
      rw [e, one_mul, one_mul] at h₂
      exact min_le_of_right_le (by linarith only [h₂])
    have hh : 2 ≤ (Fintype.card ι : ℝ) := by
      have hne : Fintype.card ι ≠ 1 := by exact_mod_cast e
      have hlt : 1 < Fintype.card ι := lt_of_le_of_ne (by exact_mod_cast hn) (Ne.symm hne)
      exact_mod_cast Nat.succ_le_of_lt hlt
    apply min_le_of_left_le
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hn)
    linarith only [mul_le_mul_of_nonneg_right hh hr, hd, h₂]
  intro s ne ho
  obtain ⟨k, hk⟩ := ne
  refine ⟨k, hk, ?_⟩
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  rcases le_total b (2*r) with h|h
  · have le : (s.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ s
    linarith only [h₂, mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr h)]
  · have le : ((signed pos).card : ℝ) ≤ s.card := by
      exact_mod_cast card_le_card ((sub s).mp ho)
    linarith only [h₁, mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr h)]

theorem free_three : (signed physical).card = 3 := by
  have e : signed physical = {5,6,7} := by
    ext i
    fin_cases i <;> simp +decide [signed, physical]
  rw [e]
  decide

theorem has_signed : ∃ j, ¬ physical j := ⟨5, by unfold physical; decide⟩

theorem uniform_eight (hr : 0 ≤ r) (hd : 0 ≤ δ) :
    Sweep physical (fun _ => r) (fun _ => b) δ ↔
      max ((δ + 4*r)/3) ((δ + 14*r)/8) ≤ b := by
  rw [sweep_iff _ _ _ _ (fun _ => hr) (Or.inr has_signed), endpoints _ _ _ _ has_signed hr hd, free_three,
    Fintype.card_fin, max_le_iff]
  norm_num [line]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith only [h,k]

theorem sharp_eight (hr : 0 ≤ r) (hd : 0 ≤ δ) :
    NoisyUniversal physical (fun _ => r) (fun _ => b) δ ↔
      max ((δ + 4*r)/3) ((δ + 14*r)/8) ≤ b := by
  rw [full_test _ _ _ _ (fun _ => hr) hd, and_iff_right (Or.inr has_signed)]
  exact uniform_eight r b δ hr hd

end Kasumi.General.Recovery
#print axioms Kasumi.General.Recovery.endpoints
#print axioms Kasumi.General.Recovery.free_three
#print axioms Kasumi.General.Recovery.has_signed
#print axioms Kasumi.General.Recovery.uniform_eight
#print axioms Kasumi.General.Recovery.sharp_eight
