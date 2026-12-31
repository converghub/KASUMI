import ImpactSurveySchedule

/-! Decimal CSV entries, interpreted as rationals. A ticket includes its own duration and grid. The validator also binds the claimed common radii for the two five-reading methods. -/
noncomputable section
namespace Kasumi.Impact.Port.SurveyApp
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas Atlas.Cylinder
open Rail.AppMaterial (Inputs Legal rig vessel)
open TrackingLens (amount amount_pos duration_pos duration_le signal app_response rate rate_mem)
open Design (Grid Channel)

variable {z : Inputs} (e : Legal z) {q p r t : ℝ} {m n j : ℕ}


structure Ticket where
  T : ℚ
  place : Option Tags
  center : ℚ
  radius : ℚ

abbrev BandData (k : ℕ) := Fin k → Ticket

def mid {k : ℕ} (w : BandData k) (i : Fin k) : ℝ := (w i).center
def err {k : ℕ} (w : BandData k) (i : Fin k) : ℝ := (w i).radius
def Faithful {k : ℕ} (w : BandData k) (signal : Fin k → ℝ) :=
  ∀ i, |mid w i-signal i| ≤ err w i

def alignedCSV {k : ℕ} (w : BandData k) (T : ℚ) (tags : Fin k → Option Tags)
    (price : Fin k → ℚ) : Bool :=
  decide (∀ i, (w i).T = T ∧ (w i).place = tags i ∧ 0 ≤ (w i).radius ∧ (w i).radius ≤ price i)

structure File where
  target : Grid
  thermal : BandData 5
  mixed : BandData 5
  stops : BandData 3
  thermalError : ℚ
  flatError : ℚ
  outputError : ℚ
  stopError : ℚ
  thermalLimit : ℚ
  mixedLimit : ℚ
  retained : Bool

def mixedPrice (c : File) : Fin 5 → ℚ :=
  ![c.flatError,c.flatError,c.outputError,c.outputError,c.outputError]

def stageOK (z : Inputs) (c : File) : Bool :=
  alignedCSV c.thermal z.duration (fun _ => none) (fun _ => c.thermalError) &&
  alignedCSV c.mixed z.duration (replay z.duration) (mixedPrice c) &&
  alignedCSV c.stops z.duration (probes c.target) (fun _ => c.stopError)

def budgetOK (c : File) : Bool :=
  decide (0 ≤ c.flatError ∧ 0 ≤ c.outputError ∧ 0 ≤ c.thermalError ∧ 0 ≤ c.stopError ∧
    5/3*c.thermalError ≤ c.thermalLimit ∧
    max (c.flatError+2*c.flatError/3) (2*c.flatError/3+16*c.outputError) ≤ c.mixedLimit)

def check (z : Inputs) (c : File) : Bool :=
  stageOK z c && budgetOK c && decide (0 < c.target.j) &&
    decide (c.retained = true ↔ (z.duration/c.target.n/(1+z.duration/c.target.n))^c.target.j ≤ 1/2)

theorem ticket_bounds {k : ℕ} {w : BandData k} {tags : Fin k → Option Tags}
    {T : ℚ} {price : Fin k → ℚ} (h : alignedCSV w T tags price = true)
    {g : Fin k → ℝ} (hw : Faithful w g) (i : Fin k) :
    |mid w i-g i| ≤ (price i:ℝ) :=
  (hw i).trans (Rat.cast_le.mpr ((of_decide_eq_true h) i).2.2.2)

theorem ticket_tags {k : ℕ} {w : BandData k} {tags : Fin k → Option Tags}
    {T : ℚ} {price : Fin k → ℚ} (h : alignedCSV w T tags price = true) :
    (∀ i, (w i).T = T) ∧ (fun i => (w i).place) = tags :=
  ⟨fun i => ((of_decide_eq_true h) i).1,funext fun i => ((of_decide_eq_true h) i).2.1⟩

theorem prices (c : File) (T : ℝ) (i : Fin 5) :
    (mixedPrice c i : ℝ) = Design.charge c.flatError c.outputError (Design.plan T i) := by
  fin_cases i <;> rfl

end Kasumi.Impact.Port.SurveyApp
#print axioms Kasumi.Impact.Port.SurveyApp.ticket_bounds
#print axioms Kasumi.Impact.Port.SurveyApp.ticket_tags
#print axioms Kasumi.Impact.Port.SurveyApp.prices
