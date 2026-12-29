import ImpactCylinderRimRoute

/-! Exact adaptive observation complexity on the physical solution
family. Arbitrary positive width budgets and admissible unit paths.
The duration, the solver prescription and the target band are known. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)


variable {r c} {p T a b : ℝ} {N : ℕ} {w : ℕ → ℝ}

def fiveDevice (hp : 0 < p) (hb : Band c a b) (T : ℝ) (N : ℕ) (s : ℝ) :=
  staticSurvey (selected v hp hb) fun y => liftHeat T N s (closedDecode p y)

def fourDevice (hp : 0 < p) (hb : Band c a b) (T : ℝ) (N : ℕ) (s u : ℝ) :=
  staticSurvey (fourth v hp hb) fun y => liftHeat T N s (fixedHeat p (dissipated T*u^2) y)

theorem survey_five (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b)
    (hn : 0 < N) (hw : Relax.Admissible 1 w N) (n : ℕ) :
    (∃ s : Survey (View c p a b) n, ∀ q g, Alternative r f c v T q g →
      surveyRun (scan q g c p T a b) s = solveBook q g c v T a b N w) ↔ 5 ≤ n := by
  constructor
  · rintro ⟨s,h⟩
    by_contra! hl
    obtain ⟨q,g,hq,hd,he⟩ := short_route f v (N:=N) (w:=w) hp hr hb hl s
    rw [h _ _ (original_alternative f v hr),h _ _ hq] at he
    exact hd he
  intro hl
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hl
  refine ⟨extendSurvey (selected v hp hb 0) k (fiveDevice v hp hb T N (w N)),?_⟩
  intro q g hq
  rw [extended_run,fiveDevice,static_run]
  have hh := hq.admissible
  exact solver_read g v hh.start hb hh.fixed (hh.duration.le.trans (min_le_left _ _)) hn hw hp

theorem survey_four (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b)
    (hn : 0 < N) (hw : Relax.Admissible 1 w N) (n : ℕ) :
    (∃ s : ℝ → Survey (View c p a b) n, ∀ q g, Alternative r f c v T q g →
      surveyRun (scan q g c p T a b) (s (amplitude q a b)) = solveBook q g c v T a b N w) ↔
      4 ≤ n := by
  constructor
  · rintro ⟨s,h⟩
    by_contra! hl
    obtain ⟨q,g,hq,hd,he⟩ := short_calibrated f v (N:=N) (w:=w) hp hr hb hl s
    rw [h _ _ (original_alternative f v hr),h _ _ hq] at he
    exact hd he
  intro hl
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hl
  refine ⟨fun u => extendSurvey (fourth v hp hb 0) k (fourDevice v hp hb T N (w N) u),?_⟩
  intro q g hq
  rw [extended_run,fourDevice,static_run]
  have hh := hq.admissible
  exact exact_four g v hp hb hh.fixed hh.start (hh.duration.le.trans (min_le_left _ _)) hn hw

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.survey_five
#print axioms Kasumi.Impact.Atlas.Cylinder.survey_four
