import free_elastic

noncomputable section
namespace Kasumi.FreeBoundary.Material
open Coupled hiding elastic
open Set Filter
open scoped Topology

/-- The second material direction slides on planes normal to the third. -/
def axial (a b s : ℝ) : Mat := ![![a,0,0],![0,b,s],![0,0,b]]

def dyad (u n : Vec) : Mat := fun i j => u i * n j

def old (k p : ℝ) (F : Mat) := k * elastic F + p / jac F

/-- j is the positive cube root of the volume ratio. -/
def excess (F : Mat) (j : ℝ) := contract F F - 3*j^2

def lifted (k p : ℝ) (F : Mat) (j : ℝ) :=
  k * (excess F j + (excess F j)^2/3) + p/j^3

theorem axial_jac (a b s : ℝ) : jac (axial a b s) = a*b^2 := by
  simp [jac,axial,Matrix.det_fin_three]
  ring

theorem axial_norm (a b s : ℝ) :
    contract (axial a b s) (axial a b s) = a^2 + 2*b^2 + s^2 := by
  simp [contract,axial,Fin.sum_univ_three]
  ring

end Kasumi.FreeBoundary.Material
end
#print axioms Kasumi.FreeBoundary.Material.axial_jac
#print axioms Kasumi.FreeBoundary.Material.axial_norm
