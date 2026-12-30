import ImpactDiffuseFrontShearCriterion

/-!
Constructive nonidentification along a joint campaign. A single smooth change of the material
works for all incident strengths, lab boosts and C¹ waves. It may be localized within any
prescribed neighborhood of a mixed state. No other visited strength is altered.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

open Calorimetry

variable {w : Medium} (D : Regime) (T : Campaign w) (hw : D.toMedium = w)
variable {a b : ℝ} {V : Set Plane}

include hw in
theorem extend_family {U : Set Plane} (hz : U ⊆ zone D T) (hv : U ⊆ V)
    (h : Family (focus D T) U a b) : Ambiguous D (result T) V a b := by
  obtain ⟨H,d,hh,hd,hs⟩ := h
  refine ⟨H,d,⟨hh.1,hh.2.1,hh.2.2.trans hv⟩,hd,fun u hu => ?_⟩
  obtain ⟨hg,hv',hl,hp⟩ := hs u hu
  have hc := common D _ hg.1.1
  exact ⟨hc,fun p h => hv' p (mt (@hv p) h),
    (zone_replay D T hw hc (fun p h => hv' p (mt (@hz p) h))).mpr hl,
    fun Q => (split_iff D Q a b u _).mpr hp⟩

include hw in
theorem ambiguity_of_failure (ha : a < b)
    (hn : ¬solvable (focus D T) (differential D a b)) :
    Ambiguous D (result T) (zone D T) a b := by
  apply extend_family D T hw (Subset.refl _) (Subset.refl _)
  exact invisible _ (zone_open D T) a b ha (mt (accessible_iff D T _ _).mp hn)

include hw in
theorem local_failure (y ε : ℝ) (he : 0 < ε) (hv : IsOpen V) (hy : hiddenState D y ∈ V) :
    ∃ l r : ℝ, y < l ∧ l < r ∧ r < y+ε ∧ arc D l r ⊆ V ∧
      Ambiguous D (result T) (V ∩ zone D T) l r := by
  obtain ⟨l,r,h₁,h₂,h₃,h₄,hp⟩ := every_neighborhood (focus D T) (hv.inter (zone_open D T))
    y ε ⟨hy,zone_member D T _ rfl⟩ he
  exact ⟨l,r,h₁,h₂,h₃,h₄.trans inter_subset_left,
    extend_family D T hw inter_subset_right (Subset.refl _) hp⟩

include hw in
theorem unvisited (ha : a < b)
    (hn : ∀ R ∈ trials T, D.mach ≠ R.regime.mach) :
    Ambiguous D (result T) (zone D T) a b := by
  have he : (windows (focus D T)).length = 0 := by
    rw [focus_count D T hw,focuses,List.length_eq_zero_iff]
    apply List.filter_eq_nil_iff.mpr
    intro R hR
    simp [hn R hR]
  exact ambiguity_of_failure D T hw ha
    (DiffuseFront.inspections _ a b ha (List.length_eq_zero_iff.mp he))

include hw in
theorem campaign_missed {n : ℕ} (a b : Fin n → ℝ) (hi : ∀ i, a i < b i)
    (hd : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (hk : focuses D (trials T) < n) :
    ∃ i, Ambiguous D (result T) (zone D T) (a i) (b i) := by
  obtain ⟨i,h⟩ := missed_band (focus D T) a b hi hd ((focus_count D T hw).trans_lt hk)
  exact ⟨i,ambiguity_of_failure D T hw (hi i) h⟩

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.extend_family
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.ambiguity_of_failure
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.local_failure
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.unvisited
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.campaign_missed
