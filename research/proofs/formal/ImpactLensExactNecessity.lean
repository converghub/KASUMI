import ImpactLensExactTemplate
import ImpactCylinderRimSlack

/-! Every nonsingular finite template has a strictly positive clearance gap. The lower bound uses an actual continuous width, including at the material seam. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface


theorem strict_cost (d : Shape) (hd : determinant (modes d) ≠ 0) :
    2/contrast < massCost (modes d) 0 1 := by
  let c : Rim.Arc := ⟨1,1,one_pos,one_pos⟩
  let y := lensDesign c (layout d one_pos) (dragMode 1)
  obtain ⟨j,_,hm⟩ := Finset.exists_max_image Finset.univ (fun i => |y i|) Finset.univ_nonempty
  have hh : |y j| < 1*contrast/2 := strict_drag c one_pos (capped d one_pos j)
  have hb := radius_bound (modes d) one_pos (d:=fun _ => |y j|) (y:=y) (w:=0)
    (fun i => by simpa using hm i (Finset.mem_univ _)) 1
  have he : solution (modes d) 1 y = dragMode 1 := decode d one_pos hd c _
  rw [he,flat,nonshock _ (by decide : (1:Fin 5) ≠ 0)] at hb
  have hl : 1 ≤ massCost (modes d) 0 1 * |y j| := by
    simpa [solution,dragMode] using hb
  have hp := pos_of_mul_pos_left (one_pos.trans_le hl) (abs_nonneg _)
  apply (div_lt_iff₀ contrast_range.1).mpr
  have h := hl.trans_lt (mul_lt_mul_of_pos_left hh hp)
  linarith

theorem strict_limit {t : Template} (h : legal t) : 2/contrast-2 < (clearance t : ℝ) := by
  have hl := (strict_cost (shape h) (shape_det h)).trans_le
    ((threshold (modes (shape h)) _).mp le_rfl 1 (by decide))
  rw [shape_peak] at hl
  exact sub_lt_iff_lt_add.mpr hl

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.strict_cost
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.strict_limit
