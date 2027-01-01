import material_stress
import material_weak

noncomputable section
namespace Kasumi.FreeBoundary.Material
open Coupled hiding elastic
open Set Filter
open scoped Topology

open MeasureTheory
open Impact.Solid (cofactor)

def liquidF (r : ℝ) : Mat := ![![6,0,0],![0,1,0],![0,0,r]]

def rigidity (z : ℝ) : ℝ := if z < 0 then 2/3 else 0
def refDensity (z : ℝ) : ℝ := if z < 0 then 128/9 else if z < 1 then 2 else 1
def grad (w : ℝ → ℝ) (X : Vec) : Mat :=
  fun i j => fderiv ℝ (place w) X (Pi.single j 1) i
def piolaField (w : ℝ → ℝ) (X : Vec) := first (rigidity (X 2)) 1 (grad w X)
def solidTensor : Mat := ![![5183/36,0,0],![0,-1/4,0],![0,0,-1/4]]
def fluidTensor : Mat := (-1/4 : ℝ) • eye
def loadVec : Vec := ![0,0,-3/2]

theorem slab_jac (r : ℝ) : jac (liquidF r) = 6*r := by
  simp [liquidF,jac,Matrix.det_fin_three]

theorem axial_balance (s : ℝ) :
    (fun i => first (2/3) 1 (axial 6 1 s) i 2) =
      ![0,8/9*s*(s^2-16),8/9*(s^2-16)-3/2] := by
  rw [axial_traction (by norm_num : (0:ℝ) < 6) one_pos]
  funext i
  fin_cases i <;> simp <;> ring

theorem prescribed_iff (s : ℝ) :
    (fun i => first (2/3) 1 (axial 6 1 s) i 2) = loadVec ↔ s^2 = 16 := by
  rw [axial_balance]
  constructor
  · intro h
    have ht : 8/9*(s^2-16)-3/2 = -3/2 := congrFun h 2
    linarith
  · intro h
    funext i
    fin_cases i <;> norm_num [h,loadVec]

theorem slab_energy (s : ℝ) :
    old (2/3) 1 (axial 6 1 s) = 431/2 + 2/9 * (s^2-16)^2 := by
  rw [axial_well]
  have h₀ : old (2/3) 1 (axial 6 1 0) = 4903/18 := by
    rw [old,axial_jac]
    simp [elastic,contract,shearStrain,deviator,gram,trace,eye,axial,Fin.sum_univ_three]
    norm_num
  rw [h₀]
  ring

theorem slab_stress {s : ℝ} (hs : s^2 = 16) :
    cauchy (2/3) 1 (axial 6 1 s) = solidTensor := by
  have h : s = 4 ∨ s = -4 := by
    have he : s^2 = (4:ℝ)^2 := by norm_num [hs]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp he
  funext i j
  rw [stress_form _ _ _ (by rw [axial_jac]; norm_num),axial_jac]
  rcases h with rfl|rfl <;> fin_cases i <;> fin_cases j <;>
    simp [solidTensor,shearStress,Coupled.elastic,piola,stretch,shearStrain,deviator,
      eye,gram,trace,Fin.sum_univ_three,axial] <;> norm_num

theorem liquid_values :
    (fun i => first 0 1 (liquidF (1/3)) i 2) = loadVec ∧
    cauchy 0 1 (liquidF (1/3)) = fluidTensor ∧
    old 0 1 (liquidF (1/3)) = 1/2 := by
  refine ⟨?_,?_,?_⟩
  · funext i
    simp only [first,zero_mul,slab_jac]
    fin_cases i <;> simp [loadVec,cofactor,liquidF,Matrix.adjugate_fin_three]
    norm_num
  · funext i j
    rw [stress_form _ _ _ (by rw [slab_jac]; norm_num),slab_jac]
    norm_num [fluidTensor,Pi.smul_apply]
  · norm_num [old,slab_jac]

end Kasumi.FreeBoundary.Material
end
#print axioms Kasumi.FreeBoundary.Material.slab_jac
#print axioms Kasumi.FreeBoundary.Material.axial_balance
#print axioms Kasumi.FreeBoundary.Material.prescribed_iff
#print axioms Kasumi.FreeBoundary.Material.slab_energy
#print axioms Kasumi.FreeBoundary.Material.slab_stress
#print axioms Kasumi.FreeBoundary.Material.liquid_values
