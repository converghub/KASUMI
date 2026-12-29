import ImpactArcProfilePointError

/-! Both computed mean intervals, including all K² and recurrence projections,
suffice for b-bit relative phase accuracy when inserted into exact outer
expressions. The lower and upper choices may differ between the two means. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

variable (p : Shape) {R N : ℝ} (hR : 0 < R) (hN : 1 < N)
variable {b : ℕ} (hl : 80 ≤ b) (hu : b ≤ 1024)

include hR hN hl hu

theorem kernel_near :
    Near (pointRun p R N b).kernel (mean (kernel (alpha p R) (beta p R))) (1/(48*2^b:ℝ)) := by
  have hh (u : Bool) := side_accuracy p hR hl hu u (parameter_near p hR hN b u u)
  exact ⟨(abs_sub_comm _ _).trans_le (hh false),(abs_sub_comm _ _).trans_le (hh true)⟩

theorem projected_accuracy (u v : Bool) :
    let q := pointRun p R N b
    let r := side u q.root
    let k := side v q.kernel
    Relative b (reading (lower R) (sound p)) (fromMeans p R r k) ∧
    Relative b (reading (above R) (sound p)) (complementMeans p R r k) := by
  intro q r k
  have hr : r = rootSide u (b/2) := by
    cases u
    · change moments h (b/2) = moments h (b/2) + 0
      rw [add_zero]
    · rfl
  have hk := side_near (kernel_near p hR hN hl hu) v
  rw [hr]
  exact transfer_relative p hR ((root_side u _).trans (mean_relative_bits b (by omega)))
    ((abs_sub_comm _ _).trans_le hk)

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.kernel_near
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.projected_accuracy
