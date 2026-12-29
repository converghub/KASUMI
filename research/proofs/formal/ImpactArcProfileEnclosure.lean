import ImpactArcProfileSectionInverse

/-! All nine section outputs use the same input and the same physical field.
The final positivity screens can reject an interval that is too wide. Their
success is not required for the inclusion statements. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

structure Evaluates (q : Request) : Prop where
  basic : Basic q
  inverse : ¬q.zero → Shifted q

structure SectionHolds (q : Request) (p : Shape) (R : ℝ) : Prop where
  slope : Holds q.slope p.s
  K : Holds q.K (ArcProfile.K p)
  minimum : Holds q.minimum (1-amplitude p)
  area : Holds q.area (reading (strip R) (fun _ => 1))
  lowerArea : Holds q.lowerArea (reading (lower R) (fun _ => 1))
  weight : Holds q.weight (reading (strip R) (sound p))
  lowerWeight : Holds q.lower (reading (lower R) (sound p))
  gasWeight : Holds q.gas (reading (above R) (sound p))
  inverse : Holds q.inverse (reading (strip R) (fun y => (sound p y)⁻¹))

theorem section_enclosure {q : Request} (hq : Evaluates q) {p : Shape} {R : ℝ}
    (hs : Selection q p R) : SectionHolds q p R := by
  have hb := hq.basic
  refine ⟨slope_band hb hs,K_band hb hs,minimum_band hb hs,?_,?_,
    weight_band hb hs,lower_band hb hs,gas_band hb hs,inverse_band hb hs hq.inverse⟩
  · rw [area hs.positive]
    exact area_band hs
  · rw [lower_area hs.positive]
    exact lower_area_band hs

theorem all_selections (q : Request) (hq : Evaluates q) :
    ∀ p R, Selection q p R →
      SectionHolds q p R ∧ IsLeast (range (sound p)) (1-amplitude p) ∧
      0 < 1-amplitude p ∧ R/2 < reading (lower R) (sound p) ∧
      R/2 < reading (above R) (sound p) := by
  intro p R hs
  exact ⟨section_enclosure hq hs,(minimum p).2,(minimum p).1,phase_bounds p hs.positive⟩

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.section_enclosure
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.all_selections
