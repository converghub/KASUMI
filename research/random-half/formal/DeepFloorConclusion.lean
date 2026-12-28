import DeepFloorResult
import DeepFloorExperiment

noncomputable section
namespace Kasumi.Grid.Deep.Tide
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Band


/-- Every branch may depend on all preceding real responses. The bound
is for the expectation of the absolute loss on each feasible input. -/
theorem risk_1024 :
    ¬ RandomCan (square 512) (region 512) 3704 (5120001/10000) :=
  Card.test Chart.funded Chart.lower_term Chart.slope_term Chart.range_bound

/-- A hard cap of at least 3705 reads is necessary for half error. -/
theorem lower_1024 : 3705 ≤ K 512 := by
  apply Nat.succ_le_of_lt
  apply lt_of_not_ge
  intro h
  exact risk_1024 ((threshold.mpr h).mono le_rfl (by norm_num))

end Kasumi.Grid.Deep.Tide
#print axioms Kasumi.Grid.Deep.Tide.risk_1024
#print axioms Kasumi.Grid.Deep.Tide.lower_1024
