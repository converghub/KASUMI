import ImpactGridBox
import ImpactBracketExamples
import ImpactAppMaterialCertified

/-!
The integer cells below are candidates, verified against real outputs by the
enclosure theorems and exact rational checks.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

def demo : Grid := ⟨4,8,2,by decide,by decide⟩

def recorded : Factors :=
  ⟨decimal 40 9937630207994250393413480331548127281163,
   decimal 40 9970405086833585600182566442347583498049,
   decimal 40 9970038152354355105428840895403986177358,
   decimal 42 3277487883933520676908611079945621688600,
   decimal 44 (-3669344792304947537255469435973206912075),
   decimal 42 3240794436010471201536056385585889619480⟩

theorem recorded_values : Covers (1/20) demo recorded := by
  have h := weights_cover 640 (T := 1/20) (by decide +kernel) (by decide +kernel) demo
  exact ⟨widen h.cut (by decide +kernel),widen h.exact (by decide +kernel),
    widen h.gain (by decide +kernel),widen h.speed (by decide +kernel),
    widen h.damping (by decide +kernel),widen h.net (by decide +kernel)⟩

theorem recorded_probe :
    Holds (decimal 42 1025290779685977202437881410026436187583)
      (SurveyApp.forwardIncrements (1/20:ℚ) (4:ℚ) (1:ℚ) (2/5:ℚ) (1/500:ℚ) demo) := by
  have h := increment_some 640 (T := 1/20) (by decide +kernel) (by decide +kernel)
    4 1 (2/5) (1/500) demo
  exact widen (increment_holds (by decide +kernel) (by decide +kernel) h) (by decide +kernel)

open Atlas.Rail.AppMaterial.Casee8b0123910002729e93d (legal)

abbrev trialInput := Atlas.Rail.AppMaterial.Casee8b0123910002729e93d.data

theorem recorded_material :
    Holds (decimal 40 2889324008940043829655387305222204234063)
      (SurveyApp.output legal demo) := by
  have h := increment_some 640 (T := trialInput.duration) (by decide +kernel) (by decide +kernel)
    (kinetic trialInput) (loading trialInput) trialInput.nu trialInput.stiffness demo
  exact widen (output_holds legal (p := 640) (by decide +kernel) h) (by decide +kernel)

def dense : Grid := ⟨1000000,1000000,32,by decide,by decide⟩

theorem tiny_attenuation :
    Holds (decimal 680 (-9999999999999899996800000000333366333862))
      (damping (meshStep ((1/10^14:ℚ):ℝ) dense.n) dense.n dense.j) := by
  have h := weights_cover 640 (T := 1/10^14) (by decide +kernel) (by decide +kernel) dense
  exact widen h.damping (by decide +kernel)

theorem late_attenuation :
    Holds (decimal 252 (-2786676771099536441953569879859999219699))
      (damping (meshStep (100:ℚ) dense.n) dense.n dense.j) := by
  have h := weights_cover 640 (T := 100) (by decide +kernel) (by decide +kernel) dense
  exact widen h.damping (by decide +kernel)

theorem rejected :
    factors 640 0 demo = none ∧ factors 640 101 dense = none ∧
    increment 640 (-1) 4 1 (2/5) (1/500) dense = none ∧
    increment 640 (100+1/10^14) 4 1 (2/5) (1/500) demo = none := by
  decide +kernel

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.recorded_values
#print axioms Kasumi.Impact.Port.GridBox.recorded_probe
#print axioms Kasumi.Impact.Port.GridBox.recorded_material
#print axioms Kasumi.Impact.Port.GridBox.tiny_attenuation
#print axioms Kasumi.Impact.Port.GridBox.late_attenuation
#print axioms Kasumi.Impact.Port.GridBox.rejected
