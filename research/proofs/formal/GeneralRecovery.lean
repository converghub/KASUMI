import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
A balance-constrained decoder for arbitrary observation fibres.
Each coordinate may select a different compatible state in the two sum tests.
No topology on states, fibre closure or extremizing state is required.
-/
noncomputable section
namespace Kasumi.General.Recovery

variable {X Y ι : Type*}

/-- A sum bound for independently selected states passes to the individual
suprema. Replacing one entry at a time avoids requiring attainment. -/
theorem sum_sup_le [Nonempty X] (s : Finset ι) (a : X → ι → ℝ) (t : ℝ)
    (h : ∀ xs : ι → X, (∑ i ∈ s, a (xs i) i) ≤ t) :
    (∑ i ∈ s, sSup (Set.range fun x => a x i)) ≤ t := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty => simpa only [Finset.sum_empty] using h (fun _ => Classical.arbitrary X)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, ← le_sub_iff_add_le]
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨x, rfl⟩
    rw [le_sub_comm]
    apply ih
    intro xs
    have hx := h (Function.update xs i x)
    rw [Finset.sum_insert hi, Function.update_self] at hx
    have he : (∑ j ∈ s, a (Function.update xs i x j) j) = ∑ j ∈ s, a (xs j) j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
    rw [he] at hx
    exact le_sub_iff_add_le'.mpr hx

variable [Fintype ι]

/-- Interpolation between the two corners includes the zero-width case. -/
theorem fit_sum (l u : ι → ℝ) (t : ℝ) (h : ∀ i, l i ≤ u i)
    (hl : ∑ i, l i ≤ t) (hu : t ≤ ∑ i, u i) :
    ∃ v : ι → ℝ, ∑ i, v i = t ∧ ∀ i, l i ≤ v i ∧ v i ≤ u i := by
  rcases (hl.trans hu).eq_or_lt with eq | lt
  · exact ⟨l, le_antisymm hl (hu.trans eq.ge), fun i => ⟨le_rfl, h i⟩⟩
  let p := (t - ∑ i, l i) / ((∑ i, u i) - ∑ i, l i)
  have d := sub_pos.mpr lt
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hl) d.le
  have hq : p ≤ 1 := div_le_one_of_le₀ (sub_le_sub hu le_rfl) d.le
  refine ⟨fun i => l i + p * (u i - l i), ?_, ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    unfold p
    rw [div_mul_cancel₀ _ d.ne', add_sub_cancel]
  intro i
  dsimp only
  have hd := sub_nonneg.mpr (h i)
  exact ⟨le_add_of_nonneg_right (mul_nonneg hp hd),
    by linarith only [mul_le_mul_of_nonneg_right hq hd]⟩

variable [Nonempty ι]

/-- Exact criterion with arbitrary coordinate intervals, including
report-specific and asymmetric tolerances. Empty fibres are harmless. -/
theorem intervals (ok : X → Y → Prop) (l u : X → Y → ι → ℝ) (total : Y → ℝ) :
    (∃ g : Y → ι → ℝ, (∀ y, ∑ i, g y i = total y) ∧
      ∀ x y, ok x y → ∀ i, l x y i ≤ g y i ∧ g y i ≤ u x y i) ↔
    (∀ x z y, ok x y → ok z y → ∀ i, l x y i ≤ u z y i) ∧
      ∀ y (xs : ι → X), (∀ i, ok (xs i) y) →
        (∑ i, l (xs i) y i) ≤ total y ∧ total y ≤ ∑ i, u (xs i) y i := by
  classical
  constructor
  · rintro ⟨g, hg, hb⟩
    refine ⟨fun x z y hx hz i => (hb x y hx i).1.trans (hb z y hz i).2, ?_⟩
    intro y xs hxs
    rw [← hg y]
    exact ⟨Finset.sum_le_sum fun i _ => (hb (xs i) y (hxs i) i).1,
      Finset.sum_le_sum fun i _ => (hb (xs i) y (hxs i) i).2⟩
  rintro ⟨pairs, sums⟩
  have pick (y : Y) : ∃ v : ι → ℝ, ∑ i, v i = total y ∧
      ∀ x, ok x y → ∀ i, l x y i ≤ v i ∧ v i ≤ u x y i := by
    by_cases he : ∃ x, ok x y
    · let A := {x : X // ok x y}
      haveI : Nonempty A := ⟨⟨he.choose, he.choose_spec⟩⟩
      let a : A → ι → ℝ := fun x => l x.val y
      let b : A → ι → ℝ := fun x i => -u x.val y i
      let L (i : ι) := sSup (Set.range fun x => a x i)
      let U (i : ι) := -sSup (Set.range fun x => b x i)
      have hL (z : A) (i : ι) : L i ≤ u z.val y i := by
        apply csSup_le (Set.range_nonempty _)
        rintro _ ⟨x, rfl⟩
        exact pairs x.val z.val y x.property z.property i
      have gap (i : ι) : L i ≤ U i := by
        apply le_neg.mpr
        apply csSup_le (Set.range_nonempty _)
        rintro _ ⟨z, rfl⟩
        exact neg_le_neg (hL z i)
      have lower : ∑ i, L i ≤ total y :=
        sum_sup_le Finset.univ a (total y) fun xs =>
          (sums y (fun i => (xs i).val) (fun i => (xs i).property)).1
      have upper : total y ≤ ∑ i, U i := by
        unfold U
        rw [Finset.sum_neg_distrib, le_neg]
        apply sum_sup_le Finset.univ b
        intro xs
        unfold b
        rw [Finset.sum_neg_distrib]
        exact neg_le_neg (sums y (fun i => (xs i).val) (fun i => (xs i).property)).2
      obtain ⟨v, hv, hv'⟩ := fit_sum L U (total y) gap lower upper
      refine ⟨v, hv, ?_⟩
      intro x hx i
      have bound (z : A) := pairs z.val x y z.property hx i
      have below : l x y i ≤ L i := by
        apply le_csSup _ (Set.mem_range_self (f := fun z : A => a z i) ⟨x, hx⟩)
        exact ⟨u x y i, by rintro _ ⟨z,rfl⟩; exact bound z⟩
      have above : U i ≤ u x y i := by
        apply neg_le.mpr
        apply le_csSup _ (Set.mem_range_self (f := fun z : A => b z i) ⟨x, hx⟩)
        exact ⟨-L i, by rintro _ ⟨z,rfl⟩; exact neg_le_neg (hL z i)⟩
      exact ⟨below.trans (hv' i).1, (hv' i).2.trans above⟩
    · let j := Classical.arbitrary ι
      refine ⟨fun i => if j = i then total y else 0, ?_, ?_⟩
      · exact Fintype.sum_ite_eq j (fun _ => total y)
      · exact fun x hx => (he ⟨x, hx⟩).elim
  choose g hg hb using pick
  exact ⟨g, hg, fun x y => hb y x⟩

/-- Exact per-coordinate error budgets with a prescribed sum.
The report relation is arbitrary and can include model and sensor uncertainty. -/
theorem sharp (ok : X → Y → Prop) (target : X → ι → ℝ) (total : Y → ℝ) (r : ι → ℝ) :
    (∃ g : Y → ι → ℝ, (∀ y, ∑ i, g y i = total y) ∧
      ∀ x y, ok x y → ∀ i, |g y i - target x i| ≤ r i) ↔
    (∀ x z y, ok x y → ok z y → ∀ i, |target x i - target z i| ≤ 2 * r i) ∧
      ∀ y (xs : ι → X), (∀ i, ok (xs i) y) →
        |(∑ i, target (xs i) i) - total y| ≤ ∑ i, r i := by
  let l : X → Y → ι → ℝ := fun x _ i => target x i - r i
  let u : X → Y → ι → ℝ := fun x _ i => target x i + r i
  have eq (g : Y → ι → ℝ) (x : X) (y : Y) (i : ι) :
      |g y i - target x i| ≤ r i ↔ l x y i ≤ g y i ∧ g y i ≤ u x y i := by
    rw [abs_le]
    unfold l u
    constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith only [h, k]
  simp_rw [eq]
  rw [intervals]
  refine and_congr ?_ ?_
  · constructor
    · intro h x z y hx hz i
      rw [abs_le]
      have h1 := h x z y hx hz i
      have h2 := h z x y hz hx i
      unfold l u at h1 h2
      constructor <;> linarith only [h1,h2]
    intro h x z y hx hz i
    unfold l u
    linarith only [(abs_le.mp (h x z y hx hz i)).2]
  apply forall_congr'
  intro y
  apply forall_congr'
  intro xs
  refine imp_congr_right fun _ => ?_
  unfold l u
  rw [abs_le, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith only [h, k]

end Kasumi.General.Recovery
#print axioms Kasumi.General.Recovery.sum_sup_le
#print axioms Kasumi.General.Recovery.fit_sum
#print axioms Kasumi.General.Recovery.intervals
#print axioms Kasumi.General.Recovery.sharp
