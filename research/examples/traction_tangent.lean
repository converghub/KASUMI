import traction_probe

/-! A tangent direction at one regular level point extends to a C¹
test tangent to every level, without a division by the moving gradient. -/
noncomputable section
namespace Kasumi.FreeBoundary.Traction
open Coupled hiding elastic

theorem trace_outer (H : Vec → ℝ) (v : Vec → Vec) (y : Vec) :
    trace (outer H v y) = fderiv ℝ H y (v y) := by
  have he : ∑ i : Axis, v y i • (Pi.single i 1 : Vec) = v y := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = fderiv ℝ H y (∑ i : Axis, v y i • (Pi.single i 1 : Vec)) := by
      simp only [trace,outer,map_sum,map_smul,smul_eq_mul]
    _ = _ := congrArg (fderiv ℝ H y) he

theorem extend_tangent {H : Vec → ℝ} (hH : ContDiff ℝ 2 H) (p w : Vec)
    (hw : fderiv ℝ H p w = 0) (hn : fderiv ℝ H p ≠ 0) :
    ∃ v : Vec → Vec, ContDiff ℝ 1 v ∧ v p = w ∧ ∀ y, trace (outer H v y) = 0 := by
  obtain ⟨u,hu⟩ : ∃ u : Vec, fderiv ℝ H p u ≠ 0 := by
    by_contra! h
    exact hn (ContinuousLinearMap.ext fun x => h x)
  let n := (fderiv ℝ H p u)⁻¹ • u
  have he : fderiv ℝ H p n = 1 := by simp [n,hu]
  have hd (z : Vec) : ContDiff ℝ 1 (fun y => fderiv ℝ H y z) :=
    (hH.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  refine ⟨fun y => (fderiv ℝ H y n) • w - (fderiv ℝ H y w) • n,
    ((hd n).smul contDiff_const).sub ((hd w).smul contDiff_const),?_,?_⟩
  · simp [he,hw]
  · intro y
    rw [trace_outer]
    simp only [map_sub,map_smul,smul_eq_mul,mul_comm (fderiv ℝ H y n),sub_self]

theorem flat_outer (p : Vec) (F : Mat) :
    contract F (outer (fun x => x 1) (fun _ => Pi.single 0 1) p) = F 0 1 := by
  have he : fderiv ℝ (fun x : Vec => x 1) p =
      (ContinuousLinearMap.proj 1 : Vec →L[ℝ] ℝ) :=
    (ContinuousLinearMap.proj 1 : Vec →L[ℝ] ℝ).hasFDerivAt.fderiv
  simp [contract,outer,he,Pi.single_apply,Fin.sum_univ_three]

end Kasumi.FreeBoundary.Traction
end
#print axioms Kasumi.FreeBoundary.Traction.trace_outer
#print axioms Kasumi.FreeBoundary.Traction.extend_tangent
#print axioms Kasumi.FreeBoundary.Traction.flat_outer
