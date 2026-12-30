import ImpactGridBoxRound
import ImpactGridBoxCrossing

/-!
Ties at both signs exercise the even rule. The rounded pair near
cancellation and the tiny direct damping use the same checker.
-/
namespace Kasumi.Impact.Port.GridBox

def rationalProbe (C : ℚ) : Request :=
  ⟨1,0,C,1,0,single,by decide +kernel,by decide +kernel⟩

theorem tie_examples :
    digits (rationalProbe 3) .probe 0 = 0 ∧
    digits (rationalProbe (-3)) .probe 0 = 0 ∧
    digits (rationalProbe 9) .probe 0 = -2 ∧
    digits (rationalProbe (-9)) .probe 0 = 2 ∧
    digits (rationalProbe 150) .probe (-1) = -2 :=
  ⟨digits_from ⟨0,.eq⟩ (by decide +kernel),
    digits_from ⟨0,.eq⟩ (by decide +kernel),
    digits_from ⟨0,.eq⟩ (by decide +kernel),
    digits_from ⟨0,.eq⟩ (by decide +kernel),
    digits_from ⟨0,.eq⟩ (by decide +kernel)⟩

theorem rounded_probes :
    digits (chamber pivot) .probe 119 = -4368143583038263546899368288871735419696 ∧
    digits (chamber (pivot+1/10^75)) .probe 118 = 2647209303150699984738100029512250260322 ∧
    digits hugeTrial .probe 111 = -6666666626666666666666666666666658333333 :=
  ⟨digits_from ⟨3,.gt⟩ (by decide +kernel),
    digits_from ⟨3,.gt⟩ (by decide +kernel),
    digits_from ⟨3,.gt⟩ (by decide +kernel)⟩

theorem rounded_damping :
    digits shortTrial .damping 679 = -999999999999989999680000000033336633386 ∧
    digits hugeTrial .damping 96 = 0 ∧
    (resolve hugeTrial .damping 0).order = .lt :=
  ⟨digits_from ⟨2,.gt⟩ (by decide +kernel),
    digits_from ⟨3,.gt⟩ (by decide +kernel),by rw [comparison_examples.2.2.2.2.1]⟩

theorem rounded_material :
    digits trialRequest .probe 40 = 2889324008940043829655387305222204234063 :=
  digits_from ⟨2,.lt⟩ (by decide +kernel)

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.tie_examples
#print axioms Kasumi.Impact.Port.GridBox.rounded_probes
#print axioms Kasumi.Impact.Port.GridBox.rounded_damping
#print axioms Kasumi.Impact.Port.GridBox.rounded_material
