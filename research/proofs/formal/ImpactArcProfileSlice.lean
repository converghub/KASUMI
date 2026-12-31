import ImpactArcProfileStrip

/-! Exact Fubini disintegration of the lower phase. A sample at a graph belongs
to its lower side, consistent with the left trace convention for the flow. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

variable (p : Shape) (R : ℝ)

def lower (R : ℝ) := strip R ∩ under R
def above (R : ℝ) := strip R \ under R

variable {R} (hR : 0 < R)
include hR

theorem arc_slice {f : ℝ → ℝ} (hf : Continuous f) :
    reading (lower R) f =
    ∫ z in -(R/2)..R/2, ∫ y in lowerY R..Cylinder.height R z, f y := by
  have hq := under_measurable hR
  rw [reading,lower,←setIntegral_indicator hq,strip,setIntegral_prod _
    ((strip_integrable hf).indicator hq),intervalIntegral.integral_of_le
    (by linarith : -(R/2) ≤ R/2)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro z hz
  have ht : (fun y => (under R).indicator (fun q => f q.2) (z,y)) =
      (Iic (Cylinder.height R z)).indicator f := by
    ext y
    simp only [indicator,under,mem_setOf_eq,mem_Iic]
  have hs := Cylinder.height_lt R hR z
  dsimp only
  rw [ht,setIntegral_indicator measurableSet_Iic,Ioc_inter_Iic,
    inf_eq_right.mpr (by linarith : Cylinder.height R z ≤ 0),
    intervalIntegral.integral_of_le (lower_lt hR z hz).le]

theorem partition {f : ℝ → ℝ} (hf : Continuous f) :
    reading (above R) f = reading (strip R) f - reading (lower R) f := by
  have hq := under_measurable hR
  have ha := strip_integrable (R := R) hf
  have hd : Disjoint (above R) (lower R) := disjoint_left.mpr fun _ hl hr => hl.2 hr.2
  have he : above R ∪ lower R = strip R := by
    ext q
    simp only [above,lower,mem_union,mem_diff,mem_inter_iff]
    tauto
  have hi := setIntegral_union hd ((strip_measurable R).inter hq)
    (ha.mono_set fun _ h => h.1) (ha.mono_set inter_subset_left)
  rw [he] at hi
  exact eq_sub_of_add_eq hi.symm

theorem area :
    reading (strip R) (fun _ => 1) = R*(2+R) := by
  rw [full_strip hR continuous_const,intervalIntegral.integral_const,smul_eq_mul,lowerY]
  ring

theorem full_weight :
    reading (strip R) (sound p) =
      R*(2+R) + R*factor p * (Real.log (den p (left R)) - Real.log (den p (1/2))) := by
  rw [full_strip hR (smooth p).continuous,integrate,primitive,primitive,zero_add,
    show lowerY R + 1/2 = left R by rw [lowerY,left]; ring]
  unfold left
  ring

theorem full_inverse :
    reading (strip R) (fun y => (sound p y)⁻¹) =
      R*(2+R) + R*factor p * (correction p (1/2) - correction p (left R)) := by
  rw [full_strip hR ((smooth p).continuous.inv₀ fun y => (sound_pos p y).ne'),
    integrate_inverse,reciprocal,reciprocal,zero_add,
    show lowerY R + 1/2 = left R by rw [lowerY,left]; ring]
  unfold left
  ring

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.arc_slice
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.partition
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.area
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.full_weight
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.full_inverse
