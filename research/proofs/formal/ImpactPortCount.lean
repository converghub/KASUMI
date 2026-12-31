import ImpactPortRecode

/-! Any positive step and spatial resolution, including zero sweeps. Exact recovery takes five adaptive readings, four with the amplitude known. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas.Cylinder
open Crossing (Profile)
open Atlas.Rail (Rig)
open Atlas.Rim (Arc)

variable {r q : Rig} (f : Profile) {c : Arc} (v : Vec) {p T a b ε B : ℝ} {n m j l : ℕ}

theorem five (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b)
    (hm : 0 < m) (hn : 0 < n) (j l : ℕ) :
    (∃ s : Survey (View c p a b) l, ∀ q g, Alternative r f c v T q g →
      surveyRun (scan q g c p T a b) s = budget q g c v T a b m n j) ↔ 5 ≤ l := by
  rw [←survey_five f v hp hr hb hn (normalized_stop hr.start hn).1 l]
  constructor
  · rintro ⟨s,h⟩
    refine ⟨relabel (trim T n) s,fun q g hq => ?_⟩
    rw [translated,h q g hq]
    exact to_control f v hb hm hn j q g hq
  rintro ⟨s,h⟩
  refine ⟨relabel (extend T m n j) s,fun q g hq => ?_⟩
  rw [translated,h q g hq]
  exact from_control f v hb hm hn j q g hq

theorem four (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b)
    (hm : 0 < m) (hn : 0 < n) (j l : ℕ) :
    (∃ s : ℝ → Survey (View c p a b) l, ∀ q g, Alternative r f c v T q g →
      surveyRun (scan q g c p T a b) (s (amplitude q a b)) = budget q g c v T a b m n j) ↔
      4 ≤ l := by
  rw [←survey_four f v hp hr hb hn (normalized_stop hr.start hn).1 l]
  constructor
  · rintro ⟨s,h⟩
    refine ⟨fun u => relabel (trim T n) (s u),fun q g hq => ?_⟩
    rw [translated,h q g hq]
    exact to_control f v hb hm hn j q g hq
  rintro ⟨s,h⟩
  refine ⟨fun u => relabel (extend T m n j) (s u),fun q g hq => ?_⟩
  rw [translated,h q g hq]
  exact from_control f v hb hm hn j q g hq

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.five
#print axioms Kasumi.Impact.Port.four
