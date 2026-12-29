import ImpactWindowLedger
import ImpactWindowArchive
import ImpactWindowShock

/-! Observable end data determine the exact ceiling independently of the off-path isentrope, the elastic reinforcement and the material label. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Window
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine Stability
open Crossing (Profile)
open Reinforced (Material Twin experiment twinBody mixedMargin)

variable {r : Rig} {k₀ : ℝ} {S : Material}
variable (f : Profile) (c : Rim.Arc)

variable (h : MaterialConditions r k₀ S)
include h

structure Trace where
  jump : ℝ
  approach : ℝ
  flux : ℝ
  temperature : ℝ
  entropyRise : ℝ

def readTrace (r : Rig) (c : Rim.Arc) (S : Material) (i : Bool) (x : X) : Trace :=
  let l := twinBody r S false i
  let m := twinBody r S true i
  let s := fun j => Rim.specificEntropy r c i (Reinforced.state S (layers r true j)) x
  ⟨m.p x-l.p x,l.v x 0-m.v x 0, Interface.rate l x axis r.D,m.θ x,s true - s false⟩

def limit (z : Trace) := min (z.jump*z.approach/2)
  (z.flux * (z.temperature*z.entropyRise))

omit h in
theorem limit_eq (r : Rig) (S : Material) (i : Bool) (x : X) (hy : x 2 < 2) :
    limit (readTrace r c S i x) = cap r := by
  have hi := factor_pos i x hy
  have mp := pre_flux r.d (r.material true) (initial r) true i x (δ := r.o.d)
  rw [plane_speed,(r.fits true).Z] at mp
  change Interface.rate (twinBody r S false i) x axis r.D = r.o.Z at mp
  rw [from_states r hi]
  change min (((phase r true true).p - (phase r true false).p)*
    (initial r - (initial r-r.o.piston))/2)
    (Interface.rate (twinBody r S false i) x axis r.D *
      ((temperature (phase r true true) * factor i x) *
       (Rim.specificEntropy r c i (layers r true true) x -
        Rim.specificEntropy r c i (layers r true false) x))) = _
  rw [mp,Rim.layer_entropy,Rim.layer_entropy,sub_sub_cancel]
  change min (((r.material true).p + r.o.d - (r.material true).p) * r.o.piston/2) _ = _
  rw [add_sub_cancel_left]

open Control
variable {a b : ℝ} {ws : List Wall}

def sampleWeight (r : Rig) (ws : List Wall) (a b : ℝ) :=
  exposure r (Control.unit (slab a b ws))

def mergedBook (f : Profile) (c : Rim.Arc) (o : Archive r) (ws : List Wall) (a b : ℝ) :=
  (o.records f c).1.ledger ws a b

def restore (f : Profile) (c : Rim.Arc) (o : Archive r) (ws : List Wall) (a b q : ℝ) :=
  Stability.swap (mergedBook f c o ws a b) (q*sampleWeight r ws a b)

theorem reconstruct (v : Models r) (s : Rim.Sample r c ws a b) (q : ℝ) :
    restore f c (inspect S v) ws a b q = report r f c S ws a b q := by
  rw [identical h v,report_eq f c h,arc_move f c s 0 q,sub_zero]
  rfl

theorem recorded (v : Models r) (s : Rim.Sample r c ws a b) :
    let l := mergedBook f c (inspect S v) ws a b
    let d := report r f c S ws a b (Stability.heat v)
    l.front = Stability.floor r f (Control.unit (slab a b ws)) ∧
    d = Stability.swap l (Stability.heat v * sampleWeight r ws a b) := by
  refine ⟨?_,(reconstruct f c h v s _).symm⟩
  rw [identical h v]
  change arcHeats r f c _ 0 0 = _
  rw [arc_eq f c (Rim.sees s),affine f (Rim.sees s),zero_mul,add_zero]

end Kasumi.Impact.Atlas.Rail.Window
#print axioms Kasumi.Impact.Atlas.Rail.Window.limit_eq
#print axioms Kasumi.Impact.Atlas.Rail.Window.reconstruct
#print axioms Kasumi.Impact.Atlas.Rail.Window.recorded
