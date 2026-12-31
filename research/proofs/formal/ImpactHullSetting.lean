import ImpactHullExact
import ImpactLensExactPhysical
import ImpactPortOutput
import ImpactRangeUniversal

/-! The physical signal on a genuine curved three-phase trial. Thermal probes use physical surface and volume measures. Grid probes use the stopped internal-energy increment. -/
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


structure Setting where
  gas : Params
  baseline : StiffPhase.EOS
  arc : Arc
  boost : Vec
  mach : ℝ
  curl : ℝ
  first : ℝ
  last : ℝ
  sites : Set ℝ
  template : Profile
  fraction : ℝ

structure Allowed (s : Setting) : Prop where
  mach : 0 ≤ s.mach
  calibrated : Calibration s.gas s.template s.boost s.mach s.curl
  sample : anchor ∈ s.sites
  radius : Rim.gap s.arc < 1/s.gas.γ
  region : Band s.arc s.first s.last
  exchange : s.fraction ∈ Ioo (0:ℝ) 1
  measure : transverse s.arc (closure s.sites) = 0

def Trial (s : Setting) (T : ℝ) (x : Heat) (r : Rig) (g : Profile) :=
  Experiment s.gas s.baseline s.arc s.boost s.mach s.curl T s.first s.last
    s.sites s.template s.fraction x r g

def signal (s : Setting) (T : ℝ) (r : Rig) (g : Profile) : Atom → ℝ
  | .scan i => LensExact.readings LensExact.broad_legal SurveyApp.width_pos r g
    s.arc s.boost T s.first s.last i
  | .delta d => read r T s.first s.last d.m d.n d.j
  | .slot d i => budget r g s.arc s.boost T s.first s.last d.m d.n d.j i

variable {s : Setting} {T : ℝ} {r : Rig} {g : Profile}

theorem attainable (hs : Allowed s) (hT : 0 < T) :
    (∃ r g, Trial s T x r g) ↔ Admissible x :=
  onto s.gas s.baseline hs.mach hs.calibrated hs.sample hs.radius hT hs.region
    hs.exchange hs.measure x

theorem response (ht : Trial s T x r g) (a : Atom) :
    signal s T r g a = value T x a := by
  have h := (show Experiment _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ from ht).field
  have hv := h.valid.trans (min_le_left _ _)
  have hb (d : Grid) :=
    band_lift g s.boost h.fixed h.range h.time hv d.layers d.steps d.j
  cases a with
  | scan i =>
    rw [signal,LensExact.calibrated _ g s.boost _ h.fixed h.range h.time hv,h.heat]
    rfl
  | delta d =>
    rw [signal,read_sum g s.boost h.fixed h.range h.time hv d.layers d.steps,hb,h.heat]
    rfl
  | slot d i =>
    rw [signal,hb,h.heat]
    rfl

end Kasumi.Impact.Port.Hull
#print axioms Kasumi.Impact.Port.Hull.attainable
#print axioms Kasumi.Impact.Port.Hull.response
