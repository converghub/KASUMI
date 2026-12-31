import GeneralShockIntegral
import GeneralObstruction
import ImpactAtlasLocalize

/-! Admissible measurements can be localized to positive times so the
gas solution can serve as a background for deformation and shear. -/
noncomputable section
namespace Kasumi.General.Shock
open Coupled MeasureTheory Filter Set
open Impact.Atlas hiding Test

variable (f : Profile) (s : ℝ) (q : Strength) {φ : Scalar}

theorem compatible : Compatible (flow f s q) where
  columns _ _ := Eventually.of_forall fun _ => by
    simp [Geometry.jump, Flow.current, flow, column_zero]
  matrix _ _ _ := Eventually.of_forall fun _ => by
    simp [Geometry.jump, Flow.current, flow, evolution_zero]

theorem admissible (t : Test (flow f s q).geo.zone φ) : Admissible (flow f s q) φ :=
  ⟨solution f s q, compatible f s q, t, finite f s q t⟩

theorem system (t : Test (flow f s q).geo.zone φ) : WeakSystem (flow f s q) φ :=
  weak_system (solution f s q) (compatible f s q) t (finite f s q t)

theorem weight_integral (t : Test (flow f s q).geo.zone φ) :
    (flow f s q).geo.window φ = ∫ x, φ x := by
  have hi : Integrable φ volume := t.smooth.continuous.integrable_of_hasCompactSupport t.compact
  have hm (c : Bool) : MeasurableSet ((flow f s q).geo.cell c) :=
    (MovingGraph.cells_open (plane s) c).measurableSet
  have h : ∀ᵐ x ∂volume, ∃! c, x ∈ (flow f s q).geo.cell c := by
    simpa only [flow, MovingGraph.geometry, Measure.restrict_univ]
      using (solution f s q).cover
  rw [Geometry.window]
  simp_rw [← integral_indicator (hm _)]
  rw [← integral_finset_sum _ (fun c _ => hi.indicator (hm c))]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  obtain ⟨c,hc,hu⟩ := hx
  rw [Finset.sum_eq_single c, indicator_of_mem hc]
  · exact fun b _ hb => indicator_of_not_mem (fun hh => hb (hu b hh)) _
  · simp

theorem localized {U : Set X} (hu : IsOpen U) {y : Vec} (hy : face (plane s) y ∈ U) :
    ∃ ψ, Admissible (flow f s q) ψ ∧ (∀ x, 0 ≤ ψ x) ∧ tsupport ψ ⊆ U ∧
      ψ (face (plane s) y) = 1 ∧ 0 < (flow f s q).geo.window ψ ∧
      0 < (flow f s q).geo.sheet ψ (flow f s q).shock := by
  obtain ⟨φ,t,hs,he⟩ := local_plateau hu isCompact_singleton (singleton_subset_iff.mpr hy)
  let ψ : Scalar := φ * φ
  have ht : Test (flow f s q).geo.zone ψ :=
    ⟨t.smooth.mul t.smooth, t.cpt.mul_right, subset_univ _⟩
  have hn : ∀ x, 0 ≤ ψ x := fun _ => mul_self_nonneg _
  have heq : ψ (face (plane s) y) = 1 := by
    rw [show ψ = φ * φ from rfl, Pi.mul_apply, he _ (mem_singleton _), one_mul]
  refine ⟨ψ, admissible f s q ht, hn, tsupport_mul_subset_left.trans hs, heq, ?_,
    detected f s q ht hn (by rw [heq]; exact one_pos)⟩
  rw [weight_integral f s q ht]
  exact integral_pos_of_integrable_nonneg_nonzero (x := face (plane s) y) ht.smooth.continuous
    (ht.smooth.continuous.integrable_of_hasCompactSupport ht.compact) hn
    (heq.trans_ne one_ne_zero)

end Kasumi.General.Shock
#print axioms Kasumi.General.Shock.compatible
#print axioms Kasumi.General.Shock.admissible
#print axioms Kasumi.General.Shock.system
#print axioms Kasumi.General.Shock.weight_integral
#print axioms Kasumi.General.Shock.localized
