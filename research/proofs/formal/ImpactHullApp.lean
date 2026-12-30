import ImpactHullExport

/-! The same upper certificates cover the application family with its rational input record. No realization claim for arbitrary app inputs is needed. -/
noncomputable section
namespace Kasumi.Impact.Port.Hull
open Cone Set
open Atlas.Realization (Admissible Tail)
open Atlas.Cylinder hiding Pattern
open Design (Grid)

open Bracket (Box Holds Inside)
variable {t : ℚ} {n k p : ℕ} {x z : Heat} {a : Atom}

variable {F : Frame n} {b : Probe} {u v : QHeat} {w : Fin n → ℚ} {c R : ℝ}

open Coupled Atlas Atlas.Realization
open Crossing (Profile Params)
open Rail (Rig)
open Rim (Arc)


open Rail.AppMaterial (Inputs Legal rig)

variable {i : Inputs} (e : Legal i) {q : ℝ}

def app (e : Legal i) (q : ℝ) : Atom → ℝ
  | .scan k => SurveyApp.scans e q SurveyApp.width_pos k
  | .delta d => SurveyApp.output e d
  | .slot d k => SurveyApp.book e q d k

variable (hq : q ∈ Ioo 0 (Rail.Stability.cap (rig e)))
include hq

theorem app_legal : Admissible (SurveyApp.heaters e q) := by
  have hp := SurveyApp.all_pos e hq
  have hr := SurveyApp.ratio_range e q
  exact ⟨hp 0,hp 1,hp 2,hr.1,hr.2,hp 4⟩

theorem app_response (a : Atom) :
    app e q a = value i.duration (SurveyApp.heaters e q) a := by
  cases a with
  | scan j => exact congrFun (SurveyApp.calibrated e hq SurveyApp.width_pos) j
  | delta d => rw [app,SurveyApp.actual e hq,SurveyApp.as_eight e hq]; rfl
  | slot d j => exact congrFun (SurveyApp.as_eight e hq d) j

theorem app_measured (ht : F.t = i.duration)
    (hy : ∀ j, |app e q (F.sample j).atom-(F.y j:ℝ)| ≤ F.r j) :
    Measured F (SurveyApp.heaters e q) := by
  intro j
  rw [ht,←app_response e hq]
  exact hy j

theorem app_bound (ht : F.t = i.duration)
    (hy : ∀ j, |app e q (F.sample j).atom-(F.y j:ℝ)| ≤ F.r j) (hh : Safe F a c R) :
    |app e q a-c| ≤ R := by
  rw [app_response e hq,←ht]
  exact hh _ (app_legal e hq) (app_measured e hq ht hy)

theorem app_impossible (ht : F.t = i.duration) (h : Ready F) (hw : Reject F w) :
    ¬ ∀ j, |app e q (F.sample j).atom-(F.y j:ℝ)| ≤ F.r j :=
  fun hy => exclusion h hw ⟨_,app_legal e hq,app_measured e hq ht hy⟩

end Kasumi.Impact.Port.Hull
#print axioms Kasumi.Impact.Port.Hull.app_legal
#print axioms Kasumi.Impact.Port.Hull.app_response
#print axioms Kasumi.Impact.Port.Hull.app_measured
#print axioms Kasumi.Impact.Port.Hull.app_bound
#print axioms Kasumi.Impact.Port.Hull.app_impossible
