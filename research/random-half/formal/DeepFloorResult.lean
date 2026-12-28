import DeepFloorBudget
import DeepFloorTrial
import DeepFloorInletGuide
import DeepFloorOceanGuide
import UpperRate

-- Reproduced by scratch/deep-floor/emit_tide.py from exact integer records.
noncomputable section
namespace Kasumi.Grid.Deep.Tide.Chart
open Large Large.Cert Extra

set_option maxRecDepth 23000
set_option maxHeartbeats 8000000

open Band

theorem funded : Supply record.plan fee := by
  have bank : ∀ j, Survey (family j).H (record.plan.guide j) record.plan.n 20 := by
    intro j
    cases j
    · exact Ocean.survey
    exact Inlet.survey
  exact supply family bank budget valid modest

theorem risk_1024 :
    ¬ RandomCan (square 512) (region 512) 3695 (51201/100) :=
  test funded lower_term slope_term range_bound

theorem lower_1024 : 3696 ≤ K 512 := by
  apply Nat.succ_le_of_lt
  apply lt_of_not_ge
  intro h
  exact risk_1024 ((threshold.mpr h).mono le_rfl (by norm_num))

end Kasumi.Grid.Deep.Tide.Chart
#print axioms Kasumi.Grid.Deep.Tide.Chart.funded
#print axioms Kasumi.Grid.Deep.Tide.Chart.risk_1024
#print axioms Kasumi.Grid.Deep.Tide.Chart.lower_1024
