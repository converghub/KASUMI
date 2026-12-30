import ImpactLensExactDesign

/-! Kernel evaluation of the rational decision and trial checks at representative and near-critical budgets. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface


theorem depth_three : design 3 = some 4 := by
  rw [selected]
  decide +kernel

theorem depth_half : design (5/2) = some 12 := by
  rw [selected]
  decide +kernel

theorem narrow : design (2498/1000) = some 16 := by
  rw [selected]
  decide +kernel

theorem near_threshold : (2497776576/1000000000:ℝ) ≤ 2/contrast-2 ∧
    2/contrast-2 < (2497776577/1000000000:ℝ) := by
  have hu : accepted (2497776577/1000000000) := by decide +kernel
  have hl : ¬ accepted (2497776576/1000000000) := by decide +kernel
  obtain ⟨hu,hl⟩ := And.intro ((permission _).mp hu) (le_of_not_gt ((permission _).not.mp hl))
  push_cast at hu hl
  exact ⟨hl,hu⟩

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.depth_three
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.depth_half
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.narrow
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.near_threshold
