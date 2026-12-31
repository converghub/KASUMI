import ImpactGridBoxAdaptive
import ImpactGridBoxPreparedExamples

/-!
First conclusive stages for all seven readings. Stage zero uses 64 bits.
A zero gain and a zero kinetic amplitude exercise the exact equality path.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

def chamber (u : ℚ) : Request :=
  ⟨1/20,u,1,2/5,1/500,demo,by decide +kernel,by decide +kernel⟩

def shortTrial : Request :=
  ⟨1/10^14,4,1,2/5,1/500,dense,by decide +kernel,by decide +kernel⟩

def lateTrial (d : Design.Grid) : Request :=
  ⟨100,4,1,2/5,1/500,d,by decide +kernel,by decide +kernel⟩

def hugeTrial : Request :=
  ⟨1/10^30,4,1,2/5,1/500,many,by decide +kernel,by decide +kernel⟩

theorem comparison_examples :
    resolve (chamber pivot) .probe 0 = ⟨3,.lt⟩ ∧
    resolve (chamber (pivot+1/10^75)) .probe 0 = ⟨3,.gt⟩ ∧
    resolve (chamber 0) .probe (-drainSum (1/20) 1 (2/5) (1/500) demo) = ⟨0,.eq⟩ ∧
    resolve (lateTrial noSweeps) .gain 0 = ⟨0,.eq⟩ ∧
    resolve hugeTrial .damping 0 = ⟨0,.lt⟩ ∧
    resolve shortTrial .speed (5/10^21) = ⟨2,.gt⟩ ∧
    resolve shortTrial .damping (-1/10^640) = ⟨1,.gt⟩ ∧
    resolve (lateTrial dense) .exact 1 = ⟨3,.lt⟩ ∧
    resolve (lateTrial noSweeps) .cut (2/10^85) = ⟨0,.gt⟩ :=
  ⟨(confirms_iff _ _ _ _).mp (by decide +kernel),
    (confirms_iff _ _ _ _).mp (by decide +kernel),
    (confirms_iff _ _ _ _).mp (by decide +kernel),
    (confirms_iff _ _ _ _).mp (by decide +kernel),
    (confirms_iff _ _ _ _).mp (by decide +kernel),
    (confirms_iff _ _ _ _).mp (by decide +kernel),
    (confirms_iff _ _ _ _).mp (by decide +kernel),
    (confirms_iff _ _ _ _).mp (by decide +kernel),
    (confirms_iff _ _ _ _).mp (by decide +kernel)⟩

open Atlas.Rail.AppMaterial.Casee8b0123910002729e93d (legal)

def trialRequest := materialRequest legal (by decide +kernel) demo

theorem material_decisions :
    resolve trialRequest .probe (2889324008940043829655387305222204234063/10^40) = ⟨2,.gt⟩ ∧
    resolve trialRequest .probe (2889324008940043829655387305222204234064/10^40) = ⟨2,.lt⟩ ∧
    resolve trialRequest .net 0 = ⟨0,.gt⟩ :=
  ⟨(confirms_iff _ _ _ _).mp (by decide +kernel),
    (confirms_iff _ _ _ _).mp (by decide +kernel),
    (confirms_iff _ _ _ _).mp (by decide +kernel)⟩

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.comparison_examples
#print axioms Kasumi.Impact.Port.GridBox.material_decisions
