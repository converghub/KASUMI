import DeepFloorData
import DeepFloorOceanGuide0
import DeepFloorOceanGuide1
import DeepFloorOceanGuide2
import DeepFloorOceanGuide3
import DeepFloorOceanGuide4
import DeepFloorOceanGuide5

-- Reproduced by scratch/deep-floor/emit_tide.py from exact integer records.
noncomputable section
namespace Kasumi.Grid.Deep.Tide.Ocean
open Large Large.Cert Extra

set_option maxRecDepth 23000
set_option maxHeartbeats 8000000

open Kasumi.Grid.Deep.Tide.Chart

def survey : Survey kernel.H (record.plan.guide false) 26 20 where
  length := by
    intro j hj
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 ∨ j=20 ∨ j=21 ∨ j=22 ∨ j=23 ∨ j=24 ∨ j=25 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  meter := by
    intro j
    change Probe (kernel.H.arc (record.lengths j.val)) ((record.bound false j.val:ℝ)/record.S) 20
    by_cases h0 : j.val = 0
    · rw [h0]
      exact anchor0.probe (by decide) kernel rfl
    by_cases h1 : j.val = 1
    · rw [h1]
      exact anchor1.probe (by decide) kernel rfl
    by_cases h2 : j.val = 2
    · rw [h2]
      exact anchor2.probe (by decide) kernel rfl
    by_cases h3 : j.val = 3
    · rw [h3]
      exact anchor3.probe (by decide) kernel rfl
    by_cases h4 : j.val = 4
    · rw [h4]
      exact anchor4.probe (by decide) kernel rfl
    by_cases h5 : j.val = 5
    · rw [h5]
      exact anchor5.probe (by decide) kernel rfl
    by_cases h6 : j.val = 6
    · rw [h6]
      exact anchor6.probe (by decide) kernel rfl
    by_cases h7 : j.val = 7
    · rw [h7]
      exact anchor7.probe (by decide) kernel rfl
    by_cases h8 : j.val = 8
    · rw [h8]
      exact anchor8.probe (by decide) kernel rfl
    by_cases h9 : j.val = 9
    · rw [h9]
      exact anchor9.probe (by decide) kernel rfl
    by_cases h10 : j.val = 10
    · rw [h10]
      exact anchor10.probe (by decide) kernel rfl
    by_cases h11 : j.val = 11
    · rw [h11]
      exact anchor11.probe (by decide) kernel rfl
    by_cases h12 : j.val = 12
    · rw [h12]
      exact anchor12.probe (by decide) kernel rfl
    by_cases h13 : j.val = 13
    · rw [h13]
      exact anchor13.probe (by decide) kernel rfl
    by_cases h14 : j.val = 14
    · rw [h14]
      exact anchor14.probe (by decide) kernel rfl
    by_cases h15 : j.val = 15
    · rw [h15]
      exact anchor15.probe (by decide) kernel rfl
    by_cases h16 : j.val = 16
    · rw [h16]
      exact anchor16.probe (by decide) kernel rfl
    by_cases h17 : j.val = 17
    · rw [h17]
      exact anchor17.probe (by decide) kernel rfl
    by_cases h18 : j.val = 18
    · rw [h18]
      exact anchor18.probe (by decide) kernel rfl
    by_cases h19 : j.val = 19
    · rw [h19]
      exact anchor19.probe (by decide) kernel rfl
    by_cases h20 : j.val = 20
    · rw [h20]
      exact anchor20.probe (by decide) kernel rfl
    by_cases h21 : j.val = 21
    · rw [h21]
      exact anchor21.probe (by decide) kernel rfl
    by_cases h22 : j.val = 22
    · rw [h22]
      exact anchor22.probe (by decide) kernel rfl
    by_cases h23 : j.val = 23
    · rw [h23]
      exact anchor23.probe (by decide) kernel rfl
    by_cases h24 : j.val = 24
    · rw [h24]
      exact anchor24.probe (by decide) kernel rfl
    have h25 : j.val = 25 := by omega
    rw [h25]
    exact anchor25.probe (by decide) kernel rfl

end Kasumi.Grid.Deep.Tide.Ocean
#print axioms Kasumi.Grid.Deep.Tide.Ocean.survey
