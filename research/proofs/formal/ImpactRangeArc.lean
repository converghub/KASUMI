import ImpactRangeImages
import ImpactCylinderRimProportional

/-! From the integral against the transverse profile to the actual shock heat of any rectangular moving chamber. The shock contribution of liquid and solid is independent of this profile. -/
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


def transverse (c : Arc) := (volume : Measure ℝ).restrict (Ioc (Rail.ArcProfile.lowerY c.R) 0)

def air (f : Profile) (c : Arc) := ∫ x, f.u x ∂transverse c

theorem open_section (c : Arc) : 0 < transverse c univ := by
  rw [transverse,Measure.restrict_apply_univ,Real.volume_Ioc,ENNReal.ofReal_pos]
  exact sub_pos.mpr (Rail.ArcProfile.lo_lt c.radius)

theorem air_pos (f : Profile) (c : Arc) : 0 < air f c := by
  have hp : Function.support f.u = univ := eq_univ_of_forall fun x => (f.pos x).ne'
  rw [air,integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall (fun x => (f.pos x).le))
    (show Integrable f.u (transverse c) from f.smooth.continuous.integrableOn_Ioc),hp]
  exact open_section c

theorem weighted (f : Profile) (c : Arc) : TrackingLens.weighted f c = c.R*air f c := by
  rw [TrackingLens.weighted,Rail.ArcProfile.full_strip c.radius f.smooth.continuous,
    intervalIntegral.integral_of_le (Rail.ArcProfile.lo_lt c.radius).le]
  rfl

theorem stationary (hD : r.D = 0) :
    TrackingLens.mask r c rectangular T a b = lensTest rectangular c T a b := by
  have he : Control.cell (Control.slab 0 T (TrackingLens.moving r c rectangular a b)) =
      Control.cell (Control.slab 0 T (lensWalls rectangular c a b)) := by
    ext y
    rw [TrackingLens.moving_mem,lens_mem,hD,zero_mul,sub_zero,abs_lt]
    rfl
  simp only [TrackingLens.mask,lensTest,Control.unit,he]

def material (r : Rig) := r.o.loss (r.material false).g.γ + r.o.loss (r.material true).g.γ

def value (r : Rig) (T a b s : ℝ) := 2*T*(b-a)*(Crossing.heatFactor r.p*s+material r)

theorem factorization (f : Profile) (v : Vec) (c : Arc)
    (hD : r.D = 0) (hT : 0 < T) (hab : a < b) :
    (report r f c v T a b).front = value r T a b (air f c) := by
  have hh := TrackingLens.shock_zero r f c rectangular hT
  rw [stationary hD,(flat_channels f v c hD).1,TrackingLens.coldFront,weighted] at hh
  have hr := c.radius
  have he := congrFun (width_scale f c v v hD (show -(c.R/2) < c.R/2 by linarith) hab hT) 0
  change (c.R/2- -(c.R/2)) * (report r f c v T a b).front =
    (b-a)*(report r f c v T (-(c.R/2)) (c.R/2)).front at he
  rw [hh,show c.R/2- -(c.R/2) = c.R by ring] at he
  apply mul_left_cancel₀ hr.ne'
  rw [he,value,material,Rail.Stability.reference]
  ring

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.open_section
#print axioms Kasumi.Impact.Atlas.Realization.air_pos
#print axioms Kasumi.Impact.Atlas.Realization.weighted
#print axioms Kasumi.Impact.Atlas.Realization.stationary
#print axioms Kasumi.Impact.Atlas.Realization.factorization
