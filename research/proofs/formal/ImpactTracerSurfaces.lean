import ImpactTracerRates

/-! On time tests the seam sees the same liquid mass as viscous
heating. The equality concerns time marginals only. The seam and
the shock fronts remain surface measures in space-time. -/
noncomputable section
namespace Kasumi.Impact.Solution
open Coupled Wedge Film MeasureTheory

def timeTest (f : ℝ → ℝ) : Bool → Scalar := fun _ z => f (z 0)

variable (d : Setup) {S : Stack} (w : Window S) {f : ℝ → ℝ}

def weightedFront (f : ℝ → ℝ) :=
  (∫ t in w.start..0, f t) * S.gas.a.heat S.gas.d +
  (∫ t in (0:ℝ)..w.finish, f t) * S.gas.reflectHeat S.liquid.load +
  (∫ t in (0:ℝ)..S.arrive, f t) * S.liquid.heat S.water.d +
  (∫ t in S.arrive..w.finish, f t) * S.water.reflectHeat S.load

theorem span_moment {a e : ℝ} (ha : a ≤ e) (l : Line) (f : ℝ → ℝ) :
    span a e l (fun z => f (z 0)) = ∫ t in a..e, f t :=
  footprint_time ha f

theorem shock_marginal (hf : Continuous f) :
    w.heat (fun z => f (z 0)) = weightedFront w f := by
  rw [w.localization]
  simp only [span_moment w.early.le,span_moment S.time_pos.le,span_moment w.late.le]
  rw [intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)]
  rfl

theorem seam_moment {a e : ℝ} (ha : a ≤ e) (f : ℝ → ℝ) :
    seamArea a e (timeTest f) = duration a e f := by
  funext l r
  exact footprint_time ha (fun t => width l r t * f t)

theorem slip_marginal (hf : Continuous f) :
    slip d w (timeTest f) = 4 * (weightedExposure w f * jointRate d) := by
  rw [slip,weightedExposure]
  split
  · rename_i hn
    have hm := Release.water_duration w hn hf
    simp only [Release.throughout,Release.early,slipLoss,seam_moment w.early.le,
      seam_moment S.time_pos.le,seam_moment w.late.le] at hm ⊢
    linear_combination 4 * jointRate d * hm
  rename_i hn
  have hm := water_duration w (le_of_not_gt hn) hf
  simp only [timeline,slipLoss,seam_moment w.early.le,seam_moment S.time_pos.le,
    seam_moment w.late.le] at hm ⊢
  linear_combination 4 * jointRate d * hm

theorem slip_mass (b i : Bool) (h : S.Oriented) (hf : Continuous f) :
    slip d w (timeTest f) =
      4 * ((∫ z in w.box, shearingMass d w b i z * f (z 0)) * jointRate d) := by
  rw [slip_marginal d w hf,(shearing_marginal d w b i h hf).2]
  rfl

end Kasumi.Impact.Solution
#print axioms Kasumi.Impact.Solution.span_moment
#print axioms Kasumi.Impact.Solution.shock_marginal
#print axioms Kasumi.Impact.Solution.seam_moment
#print axioms Kasumi.Impact.Solution.slip_marginal
#print axioms Kasumi.Impact.Solution.slip_mass
