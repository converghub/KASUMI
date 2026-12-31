import ImpactCylinderRimReprofile

/-! Local coordinates for the four non-front heats with mass and
viscosity held fixed. The family remains inside the solid time horizon. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

structure InteriorRun (r : Rig) (c : Arc) (T : ℝ) : Prop where
  fixed : r.D = 0
  start : 0 < T
  duration : T < Rail.horizon r
  order : (r.material true).g.γ ≤ (r.material false).g.γ
  pressure : Rim.gap c < 1/r.p.γ

def shearFit (T a b : ℝ) (x : Channels) :=
  Real.sqrt (3*x 2/(blockMass r a b*r.d.ν*T))

def springFit (T a b : ℝ) (x : Channels) :=
  2*(r.d.ν*T-3*x 3/(7*blockMass r a b*(shearFit r T a b x)^2))/T^2

def driftFit (T a b : ℝ) (x : Channels) :=
  Real.sqrt (x 1/(blockMass r a b*fade T))

def slipFit (T a b : ℝ) (x : Channels) :=
  x 4/(blockMass r a b*r.d.ν*T*shearFit r T a b x)

def permittedTime (T a b : ℝ) (x : Channels) :=
  let α := shearFit r T a b x
  let k := springFit r T a b x
  let F := r.material true
  min (r.d.ν/k) (min (Rail.minStretch F ^ 2 / (10*α)) (F.P * F.ρ⁻¹ / (10*k*α)))

structure InRange (r : Rig) (T a b : ℝ) (x : Channels) : Prop where
  drag : 0 < x 1
  fluid : 0 < x 2
  slip : 0 < x 4
  spring : 0 < springFit r T a b x
  duration : T < permittedTime r T a b x

variable {r c} {T a b : ℝ} {x : Channels}

theorem shear_positive (hT : 0 < T) (h : a < b) (hx : InRange r T a b x) :
    0 < shearFit r T a b x :=
  Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num) hx.fluid)
    (mul_pos (mul_pos (block_positive r h) r.d.viscosity) hT))

def adjusted (hT : 0 < T) (h : a < b) (hx : InRange r T a b x) : Rail.Drive :=
  { r.d with
    α := shearFit r T a b x
    k := springFit r T a b x
    W := driftFit r T a b x
    V := slipFit r T a b x
    shear := shear_positive hT h hx
    stiffness := hx.spring
    drift := Real.sqrt_pos.mpr (div_pos hx.drag (mul_pos (block_positive r h) (fade_pos hT)))
    slip := div_pos hx.slip (mul_pos (mul_pos (mul_pos (block_positive r h) r.d.viscosity) hT)
      (shear_positive hT h hx)) }

theorem adjusted_run (hr : InteriorRun r c T) (h : a < b) (hx : InRange r T a b x) :
    InteriorRun {r with d := adjusted hr.start h hx} c T :=
  ⟨hr.fixed,hr.start,hx.duration,hr.order,hr.pressure⟩

theorem fit_at_center (hr : InteriorRun r c T) (h : a < b) :
    let y := physicalChannels (report r f c v T a b)
    shearFit r T a b y = r.d.α ∧ springFit r T a b y = r.d.k := by
  intro y
  obtain ⟨_,hf,hs,_⟩ := chamber_laws f c v hr.fixed h hr.start
  have ht := hr.start
  have hm := block_positive r h
  have hn := r.d.viscosity
  have ha := r.d.shear
  have he : shearFit r T a b y = r.d.α := by
    rw [shearFit,show y 2 = _ from hf]
    refine Eq.trans (congrArg Real.sqrt ?_) (Real.sqrt_sq ha.le)
    field_simp
  refine ⟨he,?_⟩
  rw [springFit,he,show y 3 = _ from hs]
  field_simp
  ring

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.shear_positive
#print axioms Kasumi.Impact.Atlas.Cylinder.adjusted_run
#print axioms Kasumi.Impact.Atlas.Cylinder.fit_at_center
