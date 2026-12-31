import ImpactDiffuseFrontShearPoint

/-!
Sharp allocation across several incident shock strengths. At each target relative Mach number
the number of its own scalar windows must cover the number of separated requested bands there.
Summation is valid because a launch has exactly one incident strength.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

open Calorimetry

variable {w : Medium} (T : Campaign w)

theorem local_bound (D : Regime) (hw : D.toMedium = w) {m : ℕ} (a b : Fin m → ℝ)
    (ha : ∀ i, a i < b i)
    (hd : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (hs : ∀ i, Determines D (result T) (a i) (b i)) :
    m ≤ focuses D (trials T) := by
  rw [←focus_count D T hw]
  exact DiffuseFront.lower_bound (focus D T) a b ha hd
    (fun i => (band_iff D T hw _ _).mp (hs i))

theorem focus_step (D : Regime) (R : Trial w) (L : List (Trial w)) :
    focuses D (R::L) = focuses D L + if D.mach = R.regime.mach then 1 else 0 := by
  by_cases h : D.mach = R.regime.mach <;> simp [focuses,h]

variable {ι : Type} [Fintype ι] (D : ι → Regime)
variable (hm : Function.Injective (fun i => (D i).mach))

include hm in
theorem distinct_bound (L : List (Trial w)) : ∑ i, focuses (D i) L ≤ L.length := by
  classical
  induction L with
  | nil => simp [focuses]
  | cons R L ih =>
    simp only [focus_step,Finset.sum_add_distrib,List.length_cons]
    apply Nat.add_le_add ih
    by_cases h : ∃ i, (D i).mach = R.regime.mach
    · obtain ⟨i,hi⟩ := h
      rw [Finset.sum_eq_single i,if_pos hi]
      · intro j _ hj
        rw [if_neg (show (D j).mach ≠ R.regime.mach from fun h => hj (hm (h.trans hi.symm)))]
      simp
    push_neg at h
    simp [h]

variable (n : ι → ℕ) (a b : ∀ i, Fin (n i) → ℝ)
variable (hw : ∀ i, (D i).toMedium = w) (ha : ∀ i j, a i j < b i j)
variable (hd : ∀ i, Pairwise (fun j k => Disjoint
  (Icc (a i j) (b i j)) (Icc (a i k) (b i k))))

include hm hw ha hd in
theorem campaign_bound (hs : ∀ i j, Determines (D i) (result T) (a i j) (b i j)) :
    ∑ i, n i ≤ (trials T).length :=
  (Finset.sum_le_sum fun i _ => local_bound T (D i) (hw i) _ _ (ha i) (hd i) (hs i)).trans
    (distinct_bound D hm _)

include hm hw ha hd in
theorem campaign_deficit (hk : (trials T).length < ∑ i, n i) :
    ∃ i j, Ambiguous (D i) (result T) (zone (D i) T) (a i j) (b i j) := by
  have hn : ¬∀ i, n i ≤ focuses (D i) (trials T) := fun h =>
    (not_le.mpr hk) ((Finset.sum_le_sum fun i _ => h i).trans (distinct_bound D hm _))
  obtain ⟨i,hi⟩ := not_forall.mp hn
  exact ⟨i,campaign_missed (D i) T (hw i) _ _ (ha i) (hd i) (not_le.mp hi)⟩

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.local_bound
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.focus_step
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.distinct_bound
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.campaign_bound
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.campaign_deficit
