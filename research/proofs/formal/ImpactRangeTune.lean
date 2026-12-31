import ImpactRangePower

/-! For fixed positive shear rate the four non-front heat observations determine viscosity, stiffness, slip speed and drift. The exchange fraction is free. -/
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


def viscosity (B T A : ℝ) (x : Channels) := 3*x 2/(B*T*A^2)
def stiffness (B T A : ℝ) (x : Channels) := 6*demand x/(7*B*T^2*A^2)
def slip (A : ℝ) (x : Channels) := x 4*A/(3*x 2)
def drift (B T : ℝ) (x : Channels) := Real.sqrt (x 1/(B*fade T))

theorem fitted (hB : 0 < B) (hT : 0 < T) (hh : Produces B T d x) :
    d.ν = viscosity B T d.α x ∧ d.k = stiffness B T d.α x ∧
    d.V = slip d.α x ∧ d.W = drift B T x := by
  have ha := d.shear
  have hn := d.viscosity
  have he := fade_pos hT
  rw [viscosity,stiffness,slip,drift,demand_exact hh,hh.1,hh.2.1,hh.2.2.2,
    mul_div_cancel_left₀ _ (mul_pos hB he).ne',Real.sqrt_sq d.drift.le]
  refine ⟨?_,?_,?_,rfl⟩ <;> field_simp <;> ring

theorem unique_drive (hB : 0 < B) (hT : 0 < T) {u : Drive} (hh : Produces B T d x)
    (hu : Produces B T u x) (ha : d.α = u.α) (he : d.ξ = u.ξ) : d = u := by
  obtain ⟨hn,hk,hv,hw⟩ := fitted hB hT hh
  obtain ⟨hn',hk',hv',hw'⟩ := fitted hB hT hu
  rw [ha] at hn hk hv
  cases d
  cases u
  simp_all only [Drive.mk.injEq,and_self]

variable {ξ : ℝ}

def tune (hB : 0 < B) (hT : 0 < T) (hA : 0 < A) (hx : Tail x) (he : ξ ∈ Ioo (0:ℝ) 1) :
    Drive where
  α := A
  ν := viscosity B T A x
  k := stiffness B T A x
  V := slip A x
  W := drift B T x
  ξ := ξ
  shear := hA
  viscosity := div_pos (mul_pos (by norm_num) hx.2.1) (by positivity)
  stiffness := div_pos (mul_pos (by norm_num) (sub_pos.mpr hx.2.2.2.1)) (by positivity)
  slip := div_pos (mul_pos hx.2.2.2.2 hA) (mul_pos (by norm_num) hx.2.1)
  drift := Real.sqrt_pos.mpr (div_pos hx.1 (mul_pos hB (fade_pos hT)))
  exchange := he.1
  cap := he.2

theorem tuned (hB : 0 < B) (hT : 0 < T) (hA : 0 < A) (hx : Tail x) (he : ξ ∈ Ioo (0:ℝ) 1) :
    Produces B T (tune hB hT hA hx he) x := by
  have hf := hx.2.1
  simp only [Produces,tune,viscosity,stiffness,slip,drift,demand,
    Real.sq_sqrt (div_pos hx.1 (mul_pos hB (fade_pos hT))).le,
    mul_div_cancel₀ _ (mul_pos hB (fade_pos hT)).ne']
  refine ⟨trivial,?_,?_,?_⟩ <;> field_simp <;> ring

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.fitted
#print axioms Kasumi.Impact.Atlas.Realization.unique_drive
#print axioms Kasumi.Impact.Atlas.Realization.tuned
