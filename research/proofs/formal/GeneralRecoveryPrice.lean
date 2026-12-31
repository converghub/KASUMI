import GeneralRecoveryGuard

/-!
Cost of imposing a known total and any prescribed mask of nonnegative entries.
The factor depends only on the number of channels. The comparison is with
the best coordinatewise error, with the same observation relation.
-/
noncomputable section
namespace Kasumi.General.Recovery
open scoped Classical
open Finset

variable {X Y ι : Type*} [Fintype ι]

def factor (ι : Type*) [Fintype ι] : ℝ :=
  2 * ((Fintype.card ι : ℝ) - 1) / Fintype.card ι

def average (v : ι → ι → ℝ) (i : ι) : ℝ :=
  (∑ j, v j i) / Fintype.card ι

variable [Nonempty ι]

theorem average_total (v : ι → ι → ℝ) (t : ℝ) (h : ∀ j, ∑ i, v j i = t) :
    ∑ i, average v i = t := by
  have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [average, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← div_eq_mul_inv, mul_div_cancel_left₀ _ hn.ne']

/-- The state used at coordinate i has zero distance from itself. -/
theorem average_diagonal (v : ι → ι → ℝ) (i : ι) (r : ℝ)
    (hd : ∀ j, |v j i - v i i| ≤ 2 * r) :
    |average v i - v i i| ≤ factor ι * r := by
  have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h (j : ι) : |v j i - v i i| ≤ 2 * r - (if i = j then 2 * r else 0) := by
    by_cases eq : i = j
    · subst j
      simp
    simpa only [if_neg eq, sub_zero] using hd j
  have H := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_sum fun j _ => h j)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Fintype.sum_ite_eq i (fun _ => 2 * r)] at H
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at H
  rw [average, div_sub' hn.ne', abs_div, abs_of_pos hn, factor, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith only [H]) hn.le

omit [Nonempty ι] in
theorem factor_ge_one [Nontrivial ι] : 1 ≤ factor ι := by
  have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h2 : 2 ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast (show 2 ≤ Fintype.card ι from Fintype.one_lt_card)
  exact (one_le_div hn).mpr (by linarith only [h2])

omit [Nonempty ι] in
/-- Diameter budgets, even if different in every channel, inflate by at
most 2−2/n when the truths have the same sum at every fixed report. -/
theorem preserve [Nontrivial ι] (ok : X → Y → Prop) (target : X → ι → ℝ)
    (total : Y → ℝ) (pos : ι → Prop) (r : ι → ℝ)
    (ht : ∀ x y, ok x y → ∑ i, target x i = total y)
    (hs : ∀ x y, ok x y → ∀ i, pos i → 0 ≤ target x i)
    (hd : ∀ x z y, ok x y → ok z y → ∀ i, |target x i - target z i| ≤ 2 * r i) :
    Guarded ok target total pos (fun i => factor ι * r i) := by
  rw [guarded_iff _ _ _ _ _ hs]
  constructor
  · intro x z y hx hz i
    have hr : 0 ≤ r i := by
      have h := hd x z y hx hz i
      linarith only [h, abs_nonneg (target x i - target z i)]
    exact (hd x z y hx hz i).trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left hr factor_ge_one) zero_le_two)
  intro y xs hxs
  let v : ι → ι → ℝ := fun j => target (xs j)
  have h (i : ι) : clipped pos (v i) (fun j => factor ι * r j) i ≤ average v i ∧
      average v i ≤ v i i + factor ι * r i := by
    apply (clip_iff pos (v i) (fun j => factor ι * r j) i (average v i)).mp
    refine ⟨average_diagonal v i (r i) (fun j => hd _ _ y (hxs j) (hxs i) i), ?_⟩
    intro hi
    exact div_nonneg (Finset.sum_nonneg fun j _ => hs _ y (hxs j) i hi)
      (Nat.cast_nonneg _)
  have sum_eq := average_total v (total y) (fun j => ht _ y (hxs j))
  exact ⟨(Finset.sum_le_sum fun i _ => (h i).1).trans_eq sum_eq,
    sum_eq.ge.trans (Finset.sum_le_sum fun i _ => (h i).2)⟩

end Kasumi.General.Recovery
#print axioms Kasumi.General.Recovery.average_total
#print axioms Kasumi.General.Recovery.average_diagonal
#print axioms Kasumi.General.Recovery.factor_ge_one
#print axioms Kasumi.General.Recovery.preserve
