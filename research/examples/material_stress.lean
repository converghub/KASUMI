import material_common
import ImpactSolidLaw

noncomputable section
namespace Kasumi.FreeBoundary.Material
open Coupled hiding elastic
open Set Filter
open scoped Topology

open Impact.Solid (cofactor cofactor_rate)

def first (k p : ℝ) (F : Mat) : Mat := fun i j =>
  k * piola F i j - p / jac F ^ 2 * cofactor F i j

def cauchy (k p : ℝ) (F : Mat) : Mat :=
  fun i j => Coupled.elastic (first k p F) F i j / jac F

theorem work_split (k p : ℝ) (F H : Mat) :
    contract (first k p F) H =
      k * contract (piola F) H - p/jac F^2 * contract (cofactor F) H := by
  simp only [contract,first,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]

theorem old_rate {F : ℝ → Mat} {t : ℝ} {B : Mat} (k p : ℝ)
    (hf : ∀ i j, HasDerivAt (fun s => F s i j) (B i j) t) (hj : 0 < jac (F t)) :
    HasDerivAt (fun s => old k p (F s)) (contract (first k p (F t)) B) t := by
  have h := cofactor_rate F t B hf
  refine (((elastic_potential F t B hf).const_mul k).add
    ((hasDerivAt_const t p).div h hj.ne')).congr_deriv ?_
  rw [work_split]
  ring

theorem stress_form (k p : ℝ) (F : Mat) (hj : 0 < jac F) (i j : Axis) :
    cauchy k p F i j = k / jac F * shearStress F i j - p/jac F^2 * eye i j := by
  have he : ∑ l, cofactor F i l * F j l = eye i j * jac F := by
    fin_cases i <;> fin_cases j <;>
      simp [cofactor,Matrix.adjugate_fin_three,jac,Matrix.det_fin_three,eye,Fin.sum_univ_three] <;>
      ring
  unfold cauchy Coupled.elastic shearStress
  simp only [first,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,he,Coupled.elastic]
  field_simp
  ring

/-- The reference traction on a plane normal to direction 3. -/
theorem axial_traction {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s k p : ℝ) :
    (fun i => first k p (axial a b s) i 2) =
      ![0,(2*k/3)*s*(4*b^2+2*s^2-a^2),(2*k/3)*b*(b^2+2*s^2-a^2)-p/(a*b^3)] := by
  funext i
  simp only [first, axial_jac]
  fin_cases i <;> simp [piola,shearStrain,deviator,gram,stretch,trace,eye,
    cofactor,Matrix.adjugate_fin_three,axial,Fin.sum_univ_three] <;>
    field_simp <;> ring

theorem axial_well (a b s k p : ℝ) :
    old k p (axial a b s) = old k p (axial a b 0) +
      k/3 * s^2 * (s^2 + 4*b^2 - a^2) := by
  simp only [old,axial_jac]
  simp [elastic,shearStrain,deviator,contract,gram,trace,eye,axial,Fin.sum_univ_three]
  ring

end Kasumi.FreeBoundary.Material
end
#print axioms Kasumi.FreeBoundary.Material.work_split
#print axioms Kasumi.FreeBoundary.Material.old_rate
#print axioms Kasumi.FreeBoundary.Material.stress_form
#print axioms Kasumi.FreeBoundary.Material.axial_traction
#print axioms Kasumi.FreeBoundary.Material.axial_well
