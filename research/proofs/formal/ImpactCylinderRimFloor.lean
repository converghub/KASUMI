import ImpactCylinderRimContrast

/-! Bound on all probes with a global half-width interval. Together with
the shock–slip direction, this is the dual obstruction for noisy data. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface


def withinCap (p : ℝ) (g : Lens) := ∀ y, g.span y ∈ Icc (1:ℝ) (1+p)
def dragMode (p : ℝ) : Channels :=
  ![-(1+p/2)*(1-1/(6*cutLow^2)-7/(6*cutHigh^2)),1,-1/(6*cutLow^2),-7/(6*cutHigh^2),0]

variable {p : ℝ} {g : Lens}

theorem weighted_cap {d u w : ℝ} (hu : 0 ≤ u) (hd : d ∈ Ioo u w)
    (he : 2*d^3 = u^3+w^3) (hg : withinCap p g) :
    |∫ y in u..w, (g.span y - (1+p/2))*cutWeight d y| ≤ p/2 * (d-(u+w)/2) := by
  rw [← weight_variation hu hd he,← intervalIntegral.integral_const_mul]
  have hc : Continuous fun y => (g.span y-(1+p/2))*cutWeight d y :=
    (g.smooth.continuous.sub continuous_const).mul (weight_cont d)
  have hb : Continuous fun y => p/2*|cutWeight d y| := continuous_const.mul (weight_cont d).abs
  have hw := hd.1.le.trans hd.2.le
  refine (intervalIntegral.abs_integral_le_integral_abs hw).trans
    (intervalIntegral.integral_mono_on hw (hc.abs.intervalIntegrable _ _)
      (hb.intervalIntegrable _ _) ?_)
  intro y _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith [(hg y).1,(hg y).2]

theorem drag_pairing (c : Rim.Arc) (g : Lens) (p : ℝ) :
    lensForm c g (dragMode p) =
      (∫ y in (0:ℝ)..1, (g.span y-(1+p/2))*cutWeight cutLow y) +
      (∫ y in (1:ℝ)..2, (g.span y-(1+p/2))*cutWeight cutHigh y) := by
  have hc := g.smooth.continuous
  simp only [lensForm,LinearMap.coe_mk,AddHom.coe_mk,zeroth_band,lower_band,upper_band]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 1)
    (hc.intervalIntegrable 1 2),masked_weight,masked_weight]
  simp [dragMode]
  ring

theorem drag_bound (c : Rim.Arc) (hg : withinCap p g) :
    |lensForm c g (dragMode p)| ≤ p*contrast/2 := by
  have hl := weighted_cap le_rfl cut_intervals.1 (by rw [cut_low_cube]; norm_num) hg
  have hh := weighted_cap zero_le_one cut_intervals.2 (by rw [cut_high_cube]; norm_num) hg
  rw [drag_pairing]
  refine (abs_add_le _ _).trans ((add_le_add hl hh).trans_eq ?_)
  unfold contrast
  ring

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.weighted_cap
#print axioms Kasumi.Impact.Atlas.Cylinder.drag_pairing
#print axioms Kasumi.Impact.Atlas.Cylinder.drag_bound
