import medium_duo
import medium_modes

/-! Translation contributes no internal work. Testing the Piola stress
against any two-coordinate displacement reduces to the unit shear test. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled Material MeasureTheory

theorem duo_piola (k p : ℝ) (q : Duo) (x : Vec) :
    piola duoKernel k p q x = piola (shearKernel profile profile_smooth) k p (q 1) x := by
  simp only [piola,vol,matrix,duo_grad]

theorem duo_test (w : Duo) (x : Vec) (i j : Axis) :
    spatial (displ duoKernel w) x i j =
      spatial (displ (shearKernel profile profile_smooth) 1) x i j * w 1 := by
  rw [grad_displ,grad_displ,duo_simple w x i j,mode_simple 1 x i j]
  simp [ite_mul]

theorem duo_work (b : Body) (q w : Duo) :
    work duoKernel b q w = (momentA b * q 1 + momentB b * (q 1)^3) * w 1 := by
  have he (k p : ℝ) (x : Vec) :
      contract (piola duoKernel k p q x) (spatial (displ duoKernel w) x) =
        contract (piola (shearKernel profile profile_smooth) k p (q 1) x)
          (spatial (displ (shearKernel profile profile_smooth) 1) x) * w 1 := by
    simp only [duo_piola,contract,duo_test,Finset.sum_mul,mul_assoc]
  rw [← mode_work]
  simp only [work,he,integral_mul_const,add_mul]

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.duo_piola
#print axioms Kasumi.FreeBoundary.Medium.duo_test
#print axioms Kasumi.FreeBoundary.Medium.duo_work
