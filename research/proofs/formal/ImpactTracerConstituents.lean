import ImpactTracerExposure

/-! For the actual selected mixture the resistance heat per constituent
is the density times the square of half the velocity difference.
The identity also holds at ties and for both mirror phases. -/
noncomputable section
namespace Kasumi.Impact.Solution
open Coupled Wedge Film MeasureTheory

def phaseHeating (M : Mixture Bool) (i : Bool) (z : X) :=
  PhaseDrag.heat (velocities M z) (M.resistance z) i

def halfGap (M : Mixture Bool) (z : X) :=
  ((M.phase true).v z 2 - (M.phase false).v z 2) / 2

def pairDragLaw (M : Mixture Bool) (z : X) : Prop :=
  ∀ i, phaseHeating M i z = (M.phase i).ρ z * (halfGap M z)^2

theorem mirror_heating (B : Body) (z : X) : pairDragLaw (mirror B) z := by
  simp [pairDragLaw,phaseHeating,PhaseDrag.heat,halfGap,mirror]

theorem lateral_gap (d : Setup) (b : Bool) (z : X) :
    (lateral d b true z - lateral d b false z)/2 = drift d (z 0) := by
  simp only [lateral,sign,if_true,Bool.false_eq_true,if_false]
  ring

theorem ribbon_heating (d : Setup) (b : Bool) (z : X) (T : Ribbon) :
    pairDragLaw (ribbonPair d b z T) z := by
  induction T with
  | gas | solid => exact mirror_heating _ _
  | liquid l r a u =>
    intro i
    rw [phaseHeating,ribbonPair,wet_drag]
    exact congrArg (fun x => a.ρ * x^2) (lateral_gap d b z).symm
  | join L R c q hl hr =>
    rw [ribbonPair]
    split <;> assumption

theorem branch_heating (d : Setup) (b : Bool) (S : Stack) (z : X) :
    pairDragLaw (Release.fanPair d b S) z := by
  intro i
  rw [phaseHeating,Release.fanPair,Release.drag_heat]
  exact congrArg (fun x => Fan.rho S.water.post S.water.v (Fan.xi S.depth S.arrive z) * x^2)
    (lateral_gap d b z).symm

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool) (z : X)

theorem actual_heating : pairDragLaw (pair d w b z) z := by
  simp only [pair,ite_apply,Release.fieldPair,fieldPair,Release.afterPair]
  split_ifs <;> first | exact ribbon_heating _ _ _ _ | exact branch_heating _ _ _ _

theorem no_relative_flow (hz : z ∈ w.box) (hl : S.material z ≠ .liquid) :
    relative d w b z = 0 := by
  have he : field d w b true z = field d w b false z := by
    have hp := classification d w b true z hz
    have hm := classification d w b false z hz
    cases h : S.material z with
    | liquid => exact False.elim (hl h)
    | gas | solid =>
      rw [kind,h] at hp hm
      exact hp.trans hm.symm
  rw [relative,he,sub_self,zero_div]

theorem phase_drag_mass (hz : z ∈ w.box) :
    phaseHeating (pair d w b z) i z = materialMass d w b i .liquid 0 z * relative d w b z ^ 2 := by
  rw [actual_heating d w b z i,halfGap,field_phase,field_phase,field_phase]
  by_cases hl : S.material z = .liquid
  · simp [materialMass,hl,mass,relative]
  change _ * relative d w b z ^ 2 = _
  rw [no_relative_flow d w b z hz hl]
  simp

theorem liquid_drag_mass (hz : z ∈ w.box) :
    phaseHeating (pair d w b z) i z = materialMass d w b i .liquid 0 z * drift d (z 0) ^ 2 := by
  rw [phase_drag_mass d w b i z hz]
  by_cases hl : S.material z = .liquid
  · rw [(liquid d w b i z hz hl).1]
  simp [materialMass,hl]

end Kasumi.Impact.Solution
#print axioms Kasumi.Impact.Solution.mirror_heating
#print axioms Kasumi.Impact.Solution.lateral_gap
#print axioms Kasumi.Impact.Solution.ribbon_heating
#print axioms Kasumi.Impact.Solution.branch_heating
#print axioms Kasumi.Impact.Solution.actual_heating
#print axioms Kasumi.Impact.Solution.no_relative_flow
#print axioms Kasumi.Impact.Solution.phase_drag_mass
#print axioms Kasumi.Impact.Solution.liquid_drag_mass
