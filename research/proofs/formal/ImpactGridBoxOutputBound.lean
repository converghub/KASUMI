import ImpactGridBoxTimeBound
import ImpactGridBoxCase

/-!
Absolute error of the raw forward signal, homogeneous in starting kinetic energy.
The prescribed shear is rational and contributes no rounding width.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

variable (r : Operating p T d)
include r

theorem outflow_width :
    width (mul (gridCut p T d (duration_pos r)) (released p T)) ≤ 1/10^141 := by
  have ht := duration_pos r
  have ha := ordered (gridCut_holds p ht r.upper d)
  obtain ⟨hp,hu,hv⟩ := release_witness p ht r.upper
  exact (unit_mul_width (gridCut_positive p ht r.upper d).le hp.le (gridCut_max p ht d) hu ha hv).trans
    ((add_le_add (cut_absolute r) (release_absolute r)).trans (by decide +kernel))

theorem total_width (U C ν k : ℚ) :
    width (total p T U C ν k d (duration_pos r)) ≤ |U| * (1/10^140) := by
  have ht := duration_pos r
  have hh := ordered (sub_holds (stoppedLoss_holds p ht d)
    (mul_holds (gridCut_holds p ht r.upper d) (released_holds p ht r.upper)))
  rw [total,width_sub,point_width,add_zero,point_mul_width U _ hh,width_sub]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (add_le_add ((stoppedLoss_width p ht d r.sweeps).trans (iteration_cost r))
    (outflow_width r)).trans (by decide +kernel)

theorem increment_width {U C ν k : ℚ} {s : Box}
    (he : increment p T U C ν k d = some s) :
    width s ≤ |U| * (1/10^140) := by
  rw [increment_some p (duration_pos r) r.upper,Option.some.injEq] at he
  exact he ▸ total_width r U C ν k

omit r in
theorem output_width {z : Atlas.Rail.AppMaterial.Inputs} (hr : Operating p z.duration d)
    {s : Box} (he : output p z d = some s) : width s ≤ |kinetic z| * (1/10^140) :=
  increment_width hr he

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.outflow_width
#print axioms Kasumi.Impact.Port.GridBox.total_width
#print axioms Kasumi.Impact.Port.GridBox.increment_width
#print axioms Kasumi.Impact.Port.GridBox.output_width
