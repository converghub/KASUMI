import ImpactLensExactTemplate

/-! Two rational designs. The first uses ramps one tenth of a layer thick. The second lowers the certified width threshold below five halves. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface


def broad : Template := ⟨1/10,3/4,33/20⟩
def fine : Template := ⟨1/2000,1587/2000,1651/1000⟩

theorem broad_legal : legal broad := by decide +kernel
theorem fine_legal : legal fine := by decide +kernel

theorem broad_limit : clearance broad = 2356574/804213 := by decide +kernel

theorem fine_limit :
    clearance fine = 663243004391297337206/265362474049975644357 := by decide +kernel

theorem broad_width {p : ℝ} (hp : 3 ≤ p) : (clearance broad : ℝ) ≤ p := by
  rw [broad_limit]
  exact le_trans (by norm_num : ((2356574/804213:ℚ):ℝ) ≤ 3) hp

theorem fine_width {p : ℝ} (hp : 5/2 ≤ p) : (clearance fine : ℝ) ≤ p := by
  rw [fine_limit]
  refine le_trans ?_ hp
  norm_num

theorem broad_amplification : amplification (modes (shape broad_legal)) 3 = 5/3 := by
  rw [(shape_ceiling broad_legal (by norm_num : (0:ℝ) < 3)).mpr (broad_width le_rfl)]
  norm_num

theorem fine_amplification : amplification (modes (shape fine_legal)) (5/2) = 9/5 := by
  rw [(shape_ceiling fine_legal (by norm_num : (0:ℝ) < 5/2)).mpr (fine_width le_rfl)]
  norm_num

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.broad_legal
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.fine_legal
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.broad_limit
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.fine_limit
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.broad_width
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.fine_width
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.broad_amplification
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.fine_amplification
