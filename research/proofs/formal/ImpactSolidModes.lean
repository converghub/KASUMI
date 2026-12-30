import ImpactSolidWork

/-! The only zero-energy states are proper rotations. We also resolve all
rank-one perturbations of the identity with the prescribed material normal.
Their tangent traction vanishes exactly for longitudinal deformations. -/
noncomputable section
namespace Kasumi.Impact.Solid
open Coupled Finset

theorem transverse_zero {F : Mat} (h : transverse F = 0) :
    gram F F = uniaxial ((jac F)^2) := by
  have off : gram F F = uniaxial (gram F F 0 0) := by
    funext i j
    have e := congrFun (congrFun h i) j
    fin_cases i <;> fin_cases j <;>
      simp +decide [transverse,uniaxial,green,eye,sub_eq_zero] at e ⊢ <;> exact e
  have d : jac (gram F F) = (jac F)^2 := by
    change ((Matrix.of F).transpose * Matrix.of F).det = _
    rw [Matrix.det_mul,Matrix.det_transpose,sq]
    rfl
  rw [off,uniaxial_jac] at d
  rwa [←d]

theorem zero_energy_iff (a : Material) (F : Mat) :
    energy a F = 0 ↔ gram F F = eye ∧ jac F = 1 := by
  constructor
  · intro h
    have hc := a.speed
    have nn : 0 ≤ contract (transverse F) (transverse F) :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _
    unfold energy at h
    obtain ⟨hj,ht⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp h
    have j : jac F = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hj).resolve_left (by positivity)))
    have t := (mul_eq_zero.mp ht).resolve_left (by positivity)
    have g : transverse F = 0 := by
      funext i k
      have row := (sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg fun _ _ =>
        mul_self_nonneg _)).mp t i (mem_univ _)
      have cell := (sum_eq_zero_iff_of_nonneg (fun _ _ => mul_self_nonneg _)).mp row k (mem_univ _)
      exact mul_self_eq_zero.mp cell
    refine ⟨?_,j⟩
    rw [transverse_zero g,j,one_pow]
    funext i k
    fin_cases i <;> fin_cases k <;> simp +decide [uniaxial,eye]
  · rintro ⟨hg,hj⟩
    simp [energy,transverse,green,hg,hj,contract]

theorem shear_restoring (a : Material) {t : ℝ} (ht : t ≠ 0) :
    0 < t * contract (elastic (gradient a (shearMap t)) (shearMap t)) shearGrad := by
  rw [restoring,show t * (a.c^2 * (t+t^3)) = a.c^2 * t^2 * (1+t^2) by ring]
  exact mul_pos (mul_pos (sq_pos_of_pos a.speed) (sq_pos_of_ne_zero ht)) (by positivity)

/-- F = I + q ⊗ e₁. Only the first column may vary. -/
def mode (q : Vec) : Mat := ![![1+q 0,0,0],![q 1,1,0],![q 2,0,1]]

theorem mode_jac (q : Vec) : jac (mode q) = 1 + q 0 := by
  simp [mode,jac,Matrix.det_fin_three]

theorem mode_energy (a : Material) (q : Vec) :
    energy a (mode q) = a.c^2/2 * (∑ i, (q i)^2) := by
  rw [energy,mode_jac]
  simp +decide [transverse,contract,green,gram,eye,mode,Fin.sum_univ_three]
  ring

theorem mode_traction (a : Material) (q : Vec) (i : Axis) :
    elastic (gradient a (mode q)) (mode q) i 0 = jac (mode q) * a.c^2 * q i := by
  rw [elastic_formula,mode_jac]
  fin_cases i <;> simp +decide [elastic,stretch,transverse,green,gram,eye,mode,Fin.sum_univ_three] <;>
    ring

theorem planar_mode {F : Mat} (h : ∀ i j, j ≠ 0 → F i j = eye i j) :
    F = mode (fun i => F i 0 - axis i) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp +decide [mode,axis,eye,h _ 1 (by decide),h _ 2 (by decide)]

theorem longitudinal_iff (a : Material) {F : Mat} (hj : 0 < jac F)
    (h : ∀ i j, j ≠ 0 → F i j = eye i j) :
    (∀ i, i ≠ 0 → elastic (gradient a F) F i 0 = 0) ↔ F = uniaxial (jac F) := by
  constructor
  · intro ht
    have eq : ∀ i, i ≠ 0 → F i 0 = axis i := by
      intro i hi
      have e := ht i hi
      rw [planar_mode h,mode_traction,←planar_mode h] at e
      exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (mul_pos hj (sq_pos_of_pos a.speed)).ne')
    rw [planar_mode h,mode_jac]
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp +decide [mode,uniaxial,eq 1 (by decide),eq 2 (by decide),axis]
  · intro hF i hi
    rw [hF,uniaxial_stress]
    simp [eye,hi]

end Kasumi.Impact.Solid
#print axioms Kasumi.Impact.Solid.transverse_zero
#print axioms Kasumi.Impact.Solid.zero_energy_iff
#print axioms Kasumi.Impact.Solid.shear_restoring
#print axioms Kasumi.Impact.Solid.mode_jac
#print axioms Kasumi.Impact.Solid.mode_energy
#print axioms Kasumi.Impact.Solid.mode_traction
#print axioms Kasumi.Impact.Solid.planar_mode
#print axioms Kasumi.Impact.Solid.longitudinal_iff
