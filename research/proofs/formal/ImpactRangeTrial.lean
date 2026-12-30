import ImpactRangeBounds

/-! One test may prescribe the entire velocity germ on a set of transverse locations. Different tests may use unrelated gas laws, bands, times, Mach numbers and inlet vorticities. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Realization
open Coupled MeasureTheory Set Filter
open scoped Topology

open Cylinder
open Crossing (Profile Params)
open Rail (Rig Drive)
open Rim (Arc)

variable {f g : Profile} {S : Set ℝ} {μ : Measure ℝ} {h : ℝ}

variable {r q : Rig} {c : Arc} {T a b M N ω ρ : ℝ} {v : Vec} {x : Channels}

variable {B J Q A : ℝ} {d : Drive}

variable {ν k ξ L D : ℝ}


structure Trial where
  p : Params
  c : Arc
  v : Vec
  M : ℝ
  ω : ℝ
  T : ℝ
  a : ℝ
  b : ℝ
  S : Set ℝ
  f : Profile
  x : Channels
  mach : 0 ≤ M
  reading : Calibration p f v M ω
  anchor_in : anchor ∈ S
  gap : Rim.gap c < 1/p.γ
  time : 0 < T
  range : Band c a b

variable (t : Trial) (G : StiffPhase.EOS)

def Pinned (t : Trial) (G : StiffPhase.EOS) (hρ : 0 < ρ) (ν k ξ : ℝ) :=
  ∃ (d : Drive) (g : Profile), d.ν = ν ∧ d.k = k ∧
    Experiment t.p G t.c t.v t.M t.ω t.T t.a t.b t.S t.f ξ t.x (setup t.p G hρ d) g

theorem solver (hρ : 0 < ρ) :
    Pinned t G hρ ν k ξ ↔ Feasible (base t.p G hρ) t.c t.T t.a t.b t.S t.f t.x
      (fun d => d.ξ = ξ ∧ d.ν = ν ∧ d.k = k) := by
  constructor
  · rintro ⟨d,g,h₁,h₂,hr⟩
    exact ⟨d,g,⟨hr.exchange,h₁,h₂⟩,hr.sample,hr.field⟩
  rintro ⟨d,g,⟨hξ,hν,hk⟩,hg,hr⟩
  let R := setup t.p G hρ d
  have hi : Tunable t.p G R := ⟨rfl,rfl,rfl,le_rfl,rfl,rfl⟩
  refine ⟨d,g,hν,hk,hi,hξ,hg,hr,law (r:=R) t.mach (still t.p hg t.anchor_in t.reading) rfl t.c,
    fun z hz => ?_⟩
  have he : z ≤ R.d.ν/R.d.k := hz.2.trans (hr.valid.trans (min_le_left _ _))
  exact ⟨detection_iff R g t.c t.v hz.1 he
    (((Rail.critical_slip_nonpos R).mpr le_rfl).trans d.slip.le),
    active_flux R g t.c t.v hz.1 he⟩

def surplus (t : Trial) :=
  (t.x 0 - visible t.p t.c t.T t.a t.b t.S t.f)/exposure t.T t.a t.b

def load (t : Trial) := stress t.T t.a t.b t.x
def room (t : Trial) := transverse t.c (closure t.S)ᶜ ≠ 0
def aligned (t : Trial) (ν k : ℝ) := Tail t.x ∧ Line t.T ν k t.x

theorem load_pos (ht : Tail t.x) : 0 < load t :=
  div_pos (mul_pos (mul_pos (by norm_num) t.time) ht.2.1)
    (mul_pos two_pos (sub_pos.mpr t.range.ordered))

theorem exposed : 0 < exposure t.T t.a t.b := exposure_pos t.time t.range.ordered

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.solver
#print axioms Kasumi.Impact.Atlas.Realization.load_pos
#print axioms Kasumi.Impact.Atlas.Realization.exposed
