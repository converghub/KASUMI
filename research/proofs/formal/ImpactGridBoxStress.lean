import ImpactGridBoxExamples

/-!
Adversarial checks cover sign changes at almost cancelling sources, nearby one-sweep
durations, and binary powering beyond the measurement format. The last case retains
a tiny damping factor symbolically.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

def pivot : ℚ :=
  675476934562763484225566989297454572395581402066147686297761789085549559130/10^75

theorem both_sides :
    Holds (decimal 119 (-4368143583038263546899368288871735419697))
      (SurveyApp.forwardIncrements (1/20:ℚ) pivot (1:ℚ) (2/5:ℚ) (1/500:ℚ) demo) ∧
    Holds (decimal 118 2647209303150699984738100029512250260321)
      (SurveyApp.forwardIncrements (1/20:ℚ) (pivot+1/10^75:ℚ) (1:ℚ) (2/5:ℚ) (1/500:ℚ) demo) := by
  have h := fun U => deploy 640 (T:=1/20) (by decide +kernel) (by decide +kernel)
    U 1 (2/5) (1/500) demo
  exact ⟨widen (h pivot) (by decide +kernel),widen (h (pivot+1/10^75)) (by decide +kernel)⟩

def single : Grid := ⟨1,1,1,by decide,by decide⟩

theorem transition :
    Holds (decimal 49 (-2325700935394213331499782924060237587182))
      (net (meshStep (353092495/10^9:ℚ) 1) 1 1) ∧
    Holds (decimal 50 2713124767370246715138282408764932320946)
      (net (meshStep (353092496/10^9:ℚ) 1) 1 1) := by
  have h := weights_cover 640 (T:=353092495/10^9) (by decide +kernel) (by decide +kernel) single
  have g := weights_cover 640 (T:=353092496/10^9) (by decide +kernel) (by decide +kernel) single
  exact ⟨widen h.net (by decide +kernel),widen g.net (by decide +kernel)⟩

def many : Grid := ⟨10^20,10^20,10^20,by decide,by decide⟩

def noSweeps : Grid := ⟨1,1,0,by decide,by decide⟩

theorem frozen_and_many :
    let a := weights 0 100 noSweeps (by decide +kernel)
    let b := weights 640 (1/10^14) many (by decide +kernel)
    a.gain = point 0 ∧ a.net.hi < 0 ∧ a.damping.hi < 0 ∧
    0 < b.net.lo ∧ b.net.hi < 1/10^33 ∧ -1/10^180 ≤ b.damping.lo ∧ b.damping.hi ≤ 0 := by
  decide +kernel

theorem clocks_selected :
    requiredBits (1/10^12) (1/20) 4 demo = 96 ∧
    requiredBits (1/10^40) (1/10^14) 4 dense = 288 ∧
    requiredBits (1/10^40) (1/10^14) 4 many = 464 ∧
    requiredBits (1/10^140) (1/10^14) 4 dense = 672 ∧
    requiredBits (1/10^160) (1/10^30) 4 many = 976 ∧
    requiredBits (1/10^680) (1/10^14) 4 dense = 2720 := by
  decide +kernel

theorem many_precision :
    (∃ s, factors 976 (1/10^30) many = some s ∧ Covers (1/10^30) many s ∧
      Signed many s ∧ Uniform (1/10^160) s) ∧
    (∃ y, increment 976 (1/10^30) 4 1 (2/5) (1/500) many = some y ∧
      Holds y (SurveyApp.forwardIncrements (1/10^30:ℚ) (4:ℚ) (1:ℚ) (2/5:ℚ) (1/500:ℚ) many) ∧
      width y ≤ 1/10^160) :=
  scheduled (by decide +kernel) (by decide +kernel) (by decide +kernel)
    clocks_selected.2.2.2.2.1.le 1 (2/5) (1/500)

theorem many_probe :
    Holds (decimal 111 (-6666666626666666666666666666666658333334))
      (SurveyApp.forwardIncrements (1/10^30:ℚ) (4:ℚ) (1:ℚ) (2/5:ℚ) (1/500:ℚ) many) := by
  have h := deploy 976 (T:=1/10^30) (by decide +kernel) (by decide +kernel)
    4 1 (2/5) (1/500) many
  exact widen h (by decide +kernel)

theorem many_factored_data :
    let a := factoredDamping 880 (1/10^30) many
    commonBits (1/10^96) (1/10^96) (1/10^30) 4 many = 880 ∧
    a.base = 1/(10^50+1) ∧ a.exponent = 10^20+1 ∧
    Inside a.coefficient ⟨10^49,10^51⟩ ∧
    width a.coefficient ≤ 1/10^96*a.coefficient.lo ∧
    (weights 880 (1/10^30) many (by decide +kernel)).damping.hi = 0 := by
  decide +kernel

theorem many_factored_sign :
    let a := expanded (factoredDamping 880 (1/10^30) many)
    Holds a (damping (meshStep (1/10^30:ℚ) many.n) many.n many.j) ∧
      a.hi < 0 ∧ width a ≤ 1/10^96 * -a.hi :=
  factored_relative (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ((le_max_right _ _).trans many_factored_data.1.le)

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.both_sides
#print axioms Kasumi.Impact.Port.GridBox.transition
#print axioms Kasumi.Impact.Port.GridBox.frozen_and_many
#print axioms Kasumi.Impact.Port.GridBox.clocks_selected
#print axioms Kasumi.Impact.Port.GridBox.many_precision
#print axioms Kasumi.Impact.Port.GridBox.many_probe
#print axioms Kasumi.Impact.Port.GridBox.many_factored_data
#print axioms Kasumi.Impact.Port.GridBox.many_factored_sign
