import ImpactTrackingLensColumn

/-! Time integral of the physical conductive current at height two, by stream. Both the evolving shear modulus and the drag decay enter the primitive. -/
noncomputable section
namespace Kasumi.Impact.Atlas.TrackingLens
open Coupled MeasureTheory Set Filter PhaseAffine Control
open Cylinder
open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (g : Lens) (j : Bool)
variable {T L a b : ℝ}


open Film (sign)

def topRate (r : Rig) (i : Bool) (t : ℝ) :=
  (r.d.ν - r.d.k*t)*r.d.α^2*8/3 +
    2*(1-sign i*r.d.ξ) * Rail.drift r.d t^2 +
    r.d.ν*r.d.α*r.d.V + r.d.k*t*r.d.α^2/3

def topCurrent (r : Rig) (i : Bool) (T : ℝ) :=
  let kt := r.d.k*T^2/2
  let drift := r.d.W^2 * (1-Real.exp (-2*T))/2
  (r.d.ν*T-kt)*r.d.α^2*8/3 + 2*(1-sign i*r.d.ξ) * drift +
    r.d.ν*r.d.α*r.d.V*T + kt*r.d.α^2/3

def antiRate (r : Rig) (i : Bool) (t : ℝ) :=
  (r.d.ν*t-r.d.k*t^2/2)*(r.d.α^2*8/3) + (1-sign i*r.d.ξ) * (-Rail.drift r.d t^2) +
    r.d.ν*r.d.α*r.d.V*t + (r.d.k*t^2/2)*(r.d.α^2/3)

theorem top_deriv (i : Bool) (t : ℝ) :
    HasDerivAt (antiRate r i) (topRate r i t) t := by
  have h := (((hasDerivAt_id' t).pow 2).const_mul r.d.k).div_const 2
  apply (((((((hasDerivAt_id' t).const_mul r.d.ν).sub h).mul_const (r.d.α^2*8/3)).add
    ((drag_power r.d t).const_mul (1-sign i*r.d.ξ))).add
    ((hasDerivAt_id' t).const_mul (r.d.ν*r.d.α*r.d.V))).add
    (h.mul_const (r.d.α^2/3))).congr_deriv
  unfold topRate
  ring

theorem top_cont (i : Bool) : Continuous (topRate r i) := by
  unfold topRate Rail.drift
  fun_prop

theorem top_integral (i : Bool) (hT : 0 < T) :
    (∫ t in Ioo 0 T, topRate r i t) = topCurrent r i T := by
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hT.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => top_deriv r i t)
      ((top_cont r i).intervalIntegrable _ _)]
  have he : Real.exp (-T)^2 = Real.exp (-2*T) := by
    rw [←Real.exp_nat_mul]
    norm_num
  simp only [antiRate,topCurrent,Rail.drift,mul_pow,he,neg_zero,Real.exp_zero]
  ring

theorem top_export (i : Bool) (x : X) (hy : x 2 = 2) :
    Rail.exported r.d true i x = topRate r i (x 0) := by
  simp [Rail.exported,topRate,Rail.modulus,Rail.offset,Rail.production,Rail.visc,hy]
  ring

theorem top_pair (hT : 0 < T) :
    (∫ t in Ioo 0 T, topRate r true t + topRate r false t) =
      topCurrent r true T + topCurrent r false T := by
  have h (i : Bool) := (top_cont r i).integrableOn_Icc (a := 0) (b := T) (μ := volume)
  rw [integral_add ((h true).mono_set Ioo_subset_Icc_self) ((h false).mono_set Ioo_subset_Icc_self),
    top_integral r true hT,top_integral r false hT]

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.top_deriv
#print axioms Kasumi.Impact.Atlas.TrackingLens.top_cont
#print axioms Kasumi.Impact.Atlas.TrackingLens.top_integral
#print axioms Kasumi.Impact.Atlas.TrackingLens.top_export
#print axioms Kasumi.Impact.Atlas.TrackingLens.top_pair
