import ImpactGridBoxCost
import ImpactGridBoxStress

/-!
A single preparation serves signed probes, a material replay and the
shared binary product counts. No expanded giant power is evaluated.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

theorem prepared_values :
    let a := assemble 640 (1/20) demo (by decide +kernel)
    Inside a.factors.net recorded.net ∧
    Inside (a.forward 4 1 (2/5) (1/500)) (decimal 42 1025290779685977202437881410026436187583) ∧
    a.forward 0 0 (2/5) (1/500) = point 0 ∧
    a.forward 0 (-1) 0 1 = point (-(1/20)/(12*4^2)*((1/20+1/160)/2)) := by
  decide +kernel

theorem paired_material :
    let z := trialInput
    pairRun 640 z.duration (kinetic z) (loading z) z.nu z.stiffness demo =
      some (weights 640 z.duration demo (by decide +kernel),
        total 640 z.duration (kinetic z) (loading z) z.nu z.stiffness demo (by decide +kernel)) := by
  decide +kernel

theorem binary_examples :
    binaryProducts demo = 32 ∧ binaryProducts dense = 208 ∧ binaryProducts many = 918 := by
  decide +kernel

theorem prepared_large :
    let a := assemble 976 (1/10^30) many (by decide +kernel)
    Inside (a.forward 4 1 (2/5) (1/500))
      (decimal 111 (-6666666626666666666666666666666658333334)) ∧
    Inside a.damping.coefficient ⟨10^49,10^51⟩ ∧
    width a.damping.coefficient ≤ 1/10^96 * a.damping.coefficient.lo := by
  decide +kernel

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.prepared_values
#print axioms Kasumi.Impact.Port.GridBox.paired_material
#print axioms Kasumi.Impact.Port.GridBox.binary_examples
#print axioms Kasumi.Impact.Port.GridBox.prepared_large
