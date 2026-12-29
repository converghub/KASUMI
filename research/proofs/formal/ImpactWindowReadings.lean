import ImpactWindowMaterial

/-! Retain the entire branch tree and all surface data except the separation of solid work and shock heating. The merged entry is a reading, not an alternative material. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Window
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine Stability
open Crossing (Profile)
open Reinforced (Material Twin experiment twinBody mixedMargin)

variable {r : Rig} {k₀ : ℝ} {S : Material}
variable (f : Profile) (c : Rim.Arc)

open Control

def combine (j : Flow.Rates) : Flow.Rates := { j with work := j.work+j.shock, shock := 0 }

def merge (J : Flow.Loads Bool) : Flow.Loads Bool :=
  fun e i => if solidWave e then combine (J e i) else J e i

theorem combined (r : Rig) (q : ℝ) :
    merge (curved r f c q) = curved r f c 0 := by
  funext e i
  rw [merge,curved,curved,replace,replace]
  by_cases h : solidWave e
  · simp [h,combine,Stability.rate,Flow.physical]
  simp [h]

theorem rhs (J : Flow.Loads Bool) (i : Bool) (k : Flow.Qty) :
    Flow.rhs (merge J) i k = Flow.rhs J i k := by
  funext e
  simp only [Flow.rhs,merge]
  split
  · cases k <;> simp [Flow.rightHand,combine]
  rfl

theorem measured_rhs (r : Rig) (q : ℝ) (i : Bool) (k : Flow.Qty) :
    Flow.rhs (curved r f c q) i k = Flow.rhs (curved r f c 0) i k := by
  rw [←combined f c r q,rhs]

theorem measured_face (r : Rig) (q : ℝ) :
    Flow.faceHeat (curved r f c q) = Flow.faceHeat (curved r f c 0) := by
  funext e
  rw [Flow.faceHeat,Flow.faceHeat,curved_work,curved_work,curved_shock,curved_shock,
    curved_slip,curved_slip]
  simp only [delta]
  split <;> ring

def record (r : Rig) (c : Rim.Arc) (p : Flow.Mesh Bool) (J : Flow.Loads Bool) : Reinforced.Record :=
  (Reinforced.measure p (merge J),fun i => readout p (Rim.entropyCurrent r c i))

def observed (r : Rig) : Reinforced.Record :=
  (Reinforced.measure (Rim.mesh r f c) (curved r f c 0),Rim.entropyFlux r f c)

variable (h : MaterialConditions r k₀ S)
include h

theorem measured (q : ℝ) :
    record r c (experiment r f c S) (curved r f c q) = observed f c r := by
  rw [record,combined,data f c h]
  exact Prod.ext rfl (funext fun i => Reinforced.readout_eq (C := Rim.entropyCurrent r c i)
    (C' := Rim.entropyCurrent r c i) (packet f c h) (fun _ _ => rfl))

theorem accounts (q : ℝ) (i : Bool) (k : Flow.Qty) :
    let m := experiment r f c S
    let J := curved r f c q
    let o := (observed f c r).1
    account (Flow.source i k) (Flow.rhs J i k) m = o.account i k ∧
    Flow.residual m J i k = o.residual i k ∧ Flow.bound m J i k = o.bound i k ∧
    Flow.budget m J = o.budget := by
  intro m J o
  have he := data f c h q
  have hx := congrArg (fun d => d.account i k) he
  have hy := congrArg (fun d => d.residual i k) he
  have hz := congrArg (fun d => d.bound i k) he
  have hb := congrArg (fun d => d.budget) he
  exact ⟨hx.trans (by simp only [o,observed,Reinforced.measure,measured_rhs f c r q]),
    hy.trans (by simp only [o,observed,Reinforced.measure,Flow.residual,measured_rhs f c r q]),
    hz.trans (by simp only [o,observed,Reinforced.measure,Flow.bound,measured_rhs f c r q]),
    hb.trans (by simp only [o,observed,Reinforced.measure,Flow.budget,measured_face f c r q])⟩

end Kasumi.Impact.Atlas.Rail.Window
#print axioms Kasumi.Impact.Atlas.Rail.Window.combined
#print axioms Kasumi.Impact.Atlas.Rail.Window.rhs
#print axioms Kasumi.Impact.Atlas.Rail.Window.measured_rhs
#print axioms Kasumi.Impact.Atlas.Rail.Window.measured_face
#print axioms Kasumi.Impact.Atlas.Rail.Window.measured
#print axioms Kasumi.Impact.Atlas.Rail.Window.accounts
