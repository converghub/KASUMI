import medium_vf_radial
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound
open Set Filter
open scoped Topology NNReal

def kernel (c u r : ℝ) := (r^2-u^2)*r^2/(1+c*r^2)
def moment (c u : ℝ) := ∫ r in (-1:ℝ)..u, kernel c u r
def normalized (c u : ℝ) := (1+c*u^2)*moment c u

theorem kernel_continuous {c : ℝ} (hc : 0 ≤ c) (u : ℝ) : Continuous (kernel c u) := by
  have hn (x : ℝ) : 1+c*x^2 ≠ 0 := by positivity
  unfold kernel
  exact ((continuous_id.pow 2 |>.sub continuous_const).mul (continuous_id.pow 2)).div
    (continuous_const.add (continuous_const.mul (continuous_id.pow 2))) hn

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.kernel_continuous
