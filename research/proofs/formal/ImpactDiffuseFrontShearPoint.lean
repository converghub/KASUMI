import ImpactDiffuseFrontShearCounterexample

/-!
Even with other strengths, arbitrary boosts, transverse wave choices and signed windows, a
mixed point is determined exactly when the campaign inspected its constitutive germ. Any
finite list of uninspected points at the target strength permits simultaneous independent
perturbations.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

open Calorimetry

variable {w : Medium} (D : Regime) (T : Campaign w) (hw : D.toMedium = w)

include hw in
theorem independent_points {n : ℕ} (Y : Fin n → ℝ) (hi : Function.Injective Y)
    {V : Set Plane} (hv : IsOpen V) (hm : ∀ i, hiddenState D (Y i) ∈ V)
    (hp : ∀ i, hiddenState D (Y i) ∉ sites T) :
    ∀ᶠ u : Fin n → ℝ in 𝓝 0, ∃ G,
      Common D.toMedium G ∧ result T G = result T (energy D) ∧
      (∀ p ∉ V ∩ zone D T, G =ᶠ[𝓝 p] energy D) ∧
      ∀ i, frontHeat D G (Y i) = D.heating + u i ∧
        frontWork D G (Y i) = D.work - u i := by
  rw [←focus_sites D T hw] at hp
  have hj (i) : hiddenState D (Y i) ∈ V ∩ zone D T :=
    ⟨hm i,zone_member D T _ rfl⟩
  filter_upwards [DiffuseFront.independent_heat (focus D T) Y hi (hv.inter (zone_open D T)) hj hp]
    with u hu
  obtain ⟨G,hg,hl,hr,hs⟩ := hu
  have hc := common D _ hg.accounts.1.1
  exact ⟨G,hc,(zone_replay D T hw hc (fun p h => hr p (fun hh => h hh.2))).mpr hl.1,hr,hs⟩

include hw in
theorem campaign_point_iff (y : ℝ) :
    Knows D (result T) y ↔ hiddenState D y ∈ sites T := by
  constructor
  · intro h
    by_contra hp
    have hi : Function.Injective (fun _ : Fin 1 => y) :=
      fun _ _ _ => Subsingleton.elim _ _
    have ht : Tendsto (fun t : ℝ => fun _ : Fin 1 => t) (𝓝 0) (𝓝 0) :=
      tendsto_pi_nhds.mpr fun _ => tendsto_id
    have he := ht.eventually (independent_points D T hw _ hi isOpen_univ
      (fun _ => mem_univ _) (fun _ => hp))
    obtain ⟨d,hd,hs⟩ := Metric.mem_nhds_iff.mp he
    obtain ⟨G,hg,hl,_,hu⟩ := hs (show d/2 ∈ Metric.ball (0:ℝ) d by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hd)]
      exact half_lt_self hd)
    exact (half_pos hd).ne' (add_eq_left.mp ((hu 0).1.symm.trans (h G hg hl)))
  intro hp G hg hl
  rw [←focus_sites D T hw] at hp
  exact (DiffuseFront.point_iff (focus D T) y).mpr hp G
    (hg D rfl ⟨rest,rest⟩).unsheared (focus_necessary D T hw G hl)

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.independent_points
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.campaign_point_iff
