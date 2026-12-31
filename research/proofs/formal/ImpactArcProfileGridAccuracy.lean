import ImpactArcProfileGridBits
import ImpactArcProfileDependence

/-! A coefficient tolerance sufficient for b-bit relative phase accuracy at
the implemented grid scale. The outside geometry, factors and endpoint logs
are still evaluated in real arithmetic in this theorem. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

variable (p : Shape) {R : ℝ} (hR : 0 < R)
variable {b : ℕ} (hl : 80 ≤ b) (hu : b ≤ 1024)

include hR hl hu

theorem side_accuracy (u : Bool) {t w : ℝ}
    (hχ : |t-alpha p R| + |w-beta p R| ≤ 1/(480*2^b:ℝ)) :
    |mean (kernel (alpha p R) (beta p R))-logSide u (fixed b) t w (b/2)| ≤ 1/(48*2^b:ℝ) :=
  (log_side u (b/2) p hR (fixed_pos b) (perturb_budget hχ)).trans
    (combined_budget hl hu hχ)

theorem grid_accuracy (u v : Bool) {t w : ℝ}
    (hχ : |t-alpha p R| + |w-beta p R| ≤ 1/(480*2^b:ℝ)) :
    let r := rootSide u (b/2)
    let k := logSide v (fixed b) t w (b/2)
    Relative b (reading (lower R) (sound p)) (fromMeans p R r k) ∧
    Relative b (reading (above R) (sound p)) (complementMeans p R r k) :=
  transfer_relative p hR ((root_side u _).trans (mean_relative_bits b (by omega)))
    (side_accuracy p hR hl hu v hχ)

theorem exact_accuracy (u v : Bool) :
    let r := rootSide u (b/2)
    let k := logSide v (fixed b) (alpha p R) (beta p R) (b/2)
    Relative b (reading (lower R) (sound p)) (fromMeans p R r k) ∧
    Relative b (reading (above R) (sound p)) (complementMeans p R r k) := by
  apply grid_accuracy p hR hl hu u v
  simp only [sub_self,abs_zero,add_zero]
  positivity

theorem kernel_spread {l t a w : ℝ}
    (h₁ : |l-alpha p R| + |t-beta p R| ≤ 1/(480*2^b:ℝ))
    (h₂ : |a-alpha p R| + |w-beta p R| ≤ 1/(480*2^b:ℝ)) :
    |logSide true (fixed b) a w (b/2) - logSide false (fixed b) l t (b/2)| ≤
      1/(24*2^b:ℝ) := by
  have hp := side_accuracy p hR hl hu true h₂
  rw [abs_sub_comm] at hp
  apply (abs_sub_le _ _ _).trans
  apply (add_le_add hp (side_accuracy p hR hl hu false h₁)).trans
  exact le_of_eq (by field_simp; ring)

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.side_accuracy
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.grid_accuracy
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.exact_accuracy
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.kernel_spread
