import ImpactArcProfileMean

/-! The actual lower and upper phase integrals after rescaling. All changes of
variables are exact and require no sign assumption on the angular velocity. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

variable (p : Shape) (R : ℝ)

variable {R} (hR : 0 < R)
include hR

theorem slice_formula {u : ℝ} (hu : |u| ≤ 1/2) :
    (∫ y in lowerY R..Cylinder.height R (u*R), sound p y) =
      (Cylinder.height R (u*R)-lowerY R) + factor p *
        ((Real.log (den p (left R))-Real.log (base p R)) +
          kernel (alpha p R) (beta p R) (u^2)) := by
  rw [integrate,primitive,primitive,split_log p hR hu,
    show lowerY R + 1/2 = left R by rw [left,lowerY]; ring]
  unfold lowerY left
  ring

theorem lower_weight : reading (lower R) (sound p) = lowerWeight p R := by
  let g := fun u => Cylinder.height R (u*R)-lowerY R
  let L := Real.log (den p (left R))-Real.log (base p R)
  let q := kernel (alpha p R) (beta p R)
  have hg : Continuous g :=
    ((Cylinder.height_smooth R hR).continuous.comp
      (continuous_id.mul continuous_const)).sub continuous_const
  have hq : IntervalIntegrable (fun u : ℝ => L+q (u^2)) volume (-(1/2)) (1/2) :=
    intervalIntegrable_const.add (kernel_able p hR)
  rw [arc_slice hR (smooth p).continuous,rescale hR]
  calc
    _ = R * ∫ u in -(1/2)..1/2, g u + factor p * (L+q (u^2)) :=
      congrArg (R * ·) (intervalIntegral.integral_congr fun _ hu =>
        slice_formula p hR (unit_half hu))
    _ = _ := by
      have hm : (∫ u in -(1/2)..1/2, g u) = 1+R*mean root := height_average hR
      rw [intervalIntegral.integral_add (hg.intervalIntegrable _ _) (hq.const_mul _),
        hm,intervalIntegral.integral_const_mul,intervalIntegral.integral_add
        intervalIntegrable_const (kernel_able p hR),intervalIntegral.integral_const,
        smul_eq_mul,lowerWeight,lowerArea]
      unfold L mean
      ring

theorem gas_weight : reading (above R) (sound p) =
    (R*(2+R) + R*factor p * (Real.log (den p (left R)) - Real.log (den p (1/2)))) -
      lowerWeight p R := by
  rw [partition hR (smooth p).continuous,full_weight p hR,lower_weight p hR]

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.slice_formula
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.lower_weight
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.gas_weight
