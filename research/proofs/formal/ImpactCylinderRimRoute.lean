import ImpactCylinderRimSurvey

/-! A data-dependent choice of chambers cannot break the rank barrier.
Even along a perfectly accurate path, another physical state gives the
same entire sequence of answers and requires another eight-term result. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)


variable {r c} {T p a b : ℝ} {n N : ℕ} {w : ℕ → ℝ}

theorem original_alternative (hr : InteriorRun r c T) : Alternative r f c v T r f := by
  exact ⟨hr,fun u => admissible_motion f u hr,fun u => (pressure_iff _ _ _ _).mpr hr.pressure,
    rfl,rfl,rfl,rfl,fun _ _ _ _ _ _ => Iff.rfl,fun _ _ _ _ => ⟨rfl,fun _ => rfl,rfl⟩⟩

theorem initial_five (r : Rig) (c : Arc) (T a b : ℝ) (N : ℕ) (w : ℕ → ℝ) (k : Fin 5) :
    solveBook r f c v T a b N w (k.castLE (by decide)) =
      physicalChannels (report r f c v T a b) k := by
  fin_cases k <;> rfl

theorem solves_distinct {q : Rig} {g : Profile}
    (h : physicalChannels (report r f c v T a b) ≠ physicalChannels (report q g c v T a b)) :
    solveBook r f c v T a b N w ≠ solveBook q g c v T a b N w := by
  intro he
  apply h
  funext k
  rw [← initial_five f v r c T a b N w k,he,initial_five]

theorem short_route (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b)
    (hn : n < 5) (s : Survey (View c p a b) n) :
    ∃ q g, Alternative r f c v T q g ∧
      solveBook r f c v T a b N w ≠ solveBook q g c v T a b N w ∧
      surveyRun (scan r f c p T a b) s = surveyRun (scan q g c p T a b) s := by
  let path := visited (scan r f c p T a b) (selected v hp hb 0) s
  obtain ⟨q,g,hq,he,hg⟩ := rank_obstruction f v hr hb hn fun i => (path i).chamber
  refine ⟨q,g,hq,solves_distinct f v he,common_answers _ _ (selected v hp hb 0) _ ?_⟩
  exact fun i => hg i _ _ _ (path i).interval

theorem short_calibrated (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b)
    (hn : n < 4) (s : ℝ → Survey (View c p a b) n) :
    ∃ q g, Alternative r f c v T q g ∧
      solveBook r f c v T a b N w ≠ solveBook q g c v T a b N w ∧
      surveyRun (scan r f c p T a b) (s (amplitude r a b)) =
        surveyRun (scan q g c p T a b) (s (amplitude q a b)) := by
  let path := visited (scan r f c p T a b) (fourth v hp hb 0) (s (amplitude r a b))
  obtain ⟨q,g,hq,ha,he,hg⟩ := rank_fixed f v hr hb hn fun i => (path i).chamber
  refine ⟨q,g,hq,solves_distinct f v he,?_⟩
  rw [ha]
  exact common_answers _ _ (fourth v hp hb 0) _ fun i => hg i _ _ _ (path i).interval

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.original_alternative
#print axioms Kasumi.Impact.Atlas.Cylinder.initial_five
#print axioms Kasumi.Impact.Atlas.Cylinder.solves_distinct
#print axioms Kasumi.Impact.Atlas.Cylinder.short_route
#print axioms Kasumi.Impact.Atlas.Cylinder.short_calibrated
