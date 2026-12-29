import ImpactCylinderRimQuartet

/-! Joint recovery of radius, tension and both transverse velocities.
Axial velocity cancels identically. The formulas require no motion threshold. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

def recoveredRadius (h : ℝ) (x : Quartet) :=
  h*((x 2)^2 + (x 3)^2)/(2*x 2*x 3)

def recoveredTension (T : ℝ) (x : Quartet) :=
  ((x 2)^2 + (x 3)^2)/(8*T*x 3)

def recoveredDrift (x : Quartet) : Vec := ![0,x 0/x 2,x 1/x 3]

def recovered (T h : ℝ) (x : Quartet) : Quartet :=
  ![recoveredRadius h x,recoveredTension T x,recoveredDrift x 1,recoveredDrift x 2]

def parameters (c : Arc) (v : Vec) : Quartet := ![c.R,c.σ,v 1,v 2]

variable {r c} {T h : ℝ} {d : Arc}

theorem circle_identity (hh : 0 < h) (hs : h ≤ c.R/2) :
    h^2 + (c.R-root c h)^2 = 2*c.R*(c.R-root c h) := by
  have he := Real.sq_sqrt (root_square c (show |h| ≤ c.R/2 by rwa [abs_of_pos hh])).le
  unfold root
  linarith

theorem gain_norm (hh : 0 < h) (hs : h ≤ c.R/2) (T : ℝ) :
    (direct c T h)^2 + (curved c T h)^2 = 8*T*c.σ*curved c T h := by
  have hl : c.R * Rim.gap c = c.σ := mul_div_cancel₀ _ c.radius.ne'
  unfold direct curved
  linear_combination
    16*T^2*(Rim.gap c)^2 * circle_identity hh hs +
    32*T^2*(Rim.gap c)*(c.R-root c h) * hl

theorem extracted_parameters (hh : 0 < h) (hs : h ≤ c.R/2) (hT : 0 < T) :
    recovered T h (packet c v T h) = parameters c v := by
  obtain ⟨hb,hh'⟩ := aperture_gains hh hs hT
  have ha := hb.trans hh'
  have hd : c.R * direct c T h = 4*T*c.σ*h := by
    unfold direct Rim.gap
    have := c.radius
    field_simp
  have hr : recoveredRadius h (packet c v T h) = c.R := by
    simp [recoveredRadius,packet,gain_norm hh hs]
    apply (div_eq_iff (by positivity)).mpr
    linear_combination -2*curved c T h * hd
  have ht : recoveredTension T (packet c v T h) = c.σ := by
    simp [recoveredTension,packet,gain_norm hh hs]
    apply (div_eq_iff (by positivity)).mpr
    ring
  rw [recovered,hr,ht]
  simp [parameters,recoveredDrift,packet,mul_div_cancel_left₀ _ ha.ne',
    mul_div_cancel_left₀ _ hb.ne']

theorem four_readings (hh : 0 < h) (hs : h ≤ c.R/2) (hd : c.R ≤ d.R) (hT : 0 < T)
    (ht : T ≤ r.d.ν / r.d.k) :
    recovered T h (demix (meter r f c d v T h ∘ bipolar)) = parameters c v := by
  rw [exact_packet f v hh hs hd hT ht,extracted_parameters v hh hs hT]

theorem axial_blind (hh : 0 < h) (hs : h ≤ c.R/2) (hd : c.R ≤ d.R) (hT : 0 < T)
    (ht : T ≤ r.d.ν / r.d.k) (s : ℝ) :
    meter r f c d (v + ![s,0,0]) T h = meter r f c d v T h := by
  rw [meter_eq f _ hh hs hd hT ht,meter_eq f v hh hs hd hT ht]
  simp [packet]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.circle_identity
#print axioms Kasumi.Impact.Atlas.Cylinder.gain_norm
#print axioms Kasumi.Impact.Atlas.Cylinder.extracted_parameters
#print axioms Kasumi.Impact.Atlas.Cylinder.four_readings
#print axioms Kasumi.Impact.Atlas.Cylinder.axial_blind
