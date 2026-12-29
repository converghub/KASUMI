import ImpactCylinderRimIdeal

/-! Every limiting row is approached by a fixed sequence of globally
capped C¹ lenses. No discontinuous width is ever queried. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface


open scoped Topology

variable (c : Rim.Arc) {p : ℝ} (hp : 0 < p)

def cutDesign {p : ℝ} (hp : 0 < p) (n : ℕ) : Fin 5 → Lens :=
  ![compactLens p hp 0,compactLens p hp 1,cutLens hp first_pattern n,
    cutLens hp second_pattern n,cutLens hp third_pattern n]

theorem design_cap (n : ℕ) (j : Fin 5) : withinCap p (cutDesign hp n j) := by
  fin_cases j
  · exact global_cap hp 0
  · exact global_cap hp 1
  · exact cut_cap hp first_pattern n
  · exact cut_cap hp second_pattern n
  exact cut_cap hp third_pattern n

theorem exact_flat (n : ℕ) (x : Channels) (j : Fin 5) (hj : j = 0 ∨ j = 1) :
    lensDesign c (cutDesign hp n) x j = idealSignal p x j := by
  have he (k : Fin 5) : lensForm c (compactLens p hp k) x =
      x 0 + (2+p*(lowMean k+highMean k))/2*x 1 +
      3*(1/3+p*lowSquare k)*x 2 + 3/7*(7/3+p*highSquare k)*x 3 +
      (1+p*seamValue k)*x 4 := by
    obtain ⟨a,b,d,e⟩ := compact_moments c hp k
    simp only [lensForm,LinearMap.coe_mk,AddHom.coe_mk,a,b,d,e]
  rcases hj with rfl|rfl <;>
    simp [lensDesign,cutDesign,he,lowMean,highMean,lowSquare,highSquare,seamValue,idealSignal,rawTotal]
  ring

theorem ideal_limit (x : Channels) (j : Fin 5) :
    Tendsto (fun n => lensDesign c (cutDesign hp n) x j) atTop (𝓝 (idealSignal p x j)) := by
  fin_cases j
  · exact tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
      (exact_flat c hp n x 0 (.inl rfl)).symm)
  · exact tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
      (exact_flat c hp n x 1 (.inr rfl)).symm)
  · change Tendsto (fun n => lensForm c (cutLens hp first_pattern n) x) _ (𝓝 (idealSignal p x 2))
    convert signal_limit c hp first_pattern x using 2
    simp [idealSignal,contrast,hp.ne']
    ring
  · change Tendsto (fun n => lensForm c (cutLens hp second_pattern n) x) _ (𝓝 (idealSignal p x 3))
    convert signal_limit c hp second_pattern x using 2
    simp [idealSignal,contrast,hp.ne']
    ring
  change Tendsto (fun n => lensForm c (cutLens hp third_pattern n) x) _ (𝓝 (idealSignal p x 4))
  convert signal_limit c hp third_pattern x using 2
  simp [idealSignal,hp.ne']
  ring

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.design_cap
#print axioms Kasumi.Impact.Atlas.Cylinder.exact_flat
#print axioms Kasumi.Impact.Atlas.Cylinder.ideal_limit
