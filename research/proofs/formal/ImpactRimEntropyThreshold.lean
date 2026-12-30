import ImpactRimEntropyTotal

/-! The exact gap between the thresholds vanishes at perfect thermal
contact. With a hotter downstream solid the mixture may pass even when
one constituent fails. All examples retain the same mechanical laws. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rim
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open Curved (shock)
open Rail (Rig plane sideState layers air top slipFace)

variable (r : Rig) (f : Profile) (c : Arc)

theorem threshold_gap :
    Rail.criticalSlip r - mixtureCriticalSlip r =
      (2 * r.d.ξ * r.d.W^2 / 3) *
      (temperature (Rail.phase r true true) - temperature (Rail.phase r false true)) /
      (r.d.ν * r.d.α * temperature (Rail.phase r false true)) := by
  rw [Rail.criticalSlip,mixtureCriticalSlip,Rail.through_initial,mean_formula,
    show Rail.drift r.d 0 = r.d.W by simp [Rail.drift]]
  ring

theorem threshold_order :
    mixtureCriticalSlip r < Rail.criticalSlip r ↔
      (r.material false).g.γ < (r.material true).g.γ := by
  rw [←sub_pos,threshold_gap,div_pos_iff_of_pos_right
      (mul_pos (mul_pos r.d.viscosity r.d.shear) (temperature_pos _)),
    mul_pos_iff_of_pos_left (div_pos (mul_pos (mul_pos zero_lt_two r.d.exchange)
      (sq_pos_of_pos r.d.drift)) (by norm_num)),sub_pos,←not_le,
    Rail.downstream_temperature_order,not_le]

def separatingRig : Rig :=
  { Rail.mismatchRig with d := { Rail.mismatchDrive with V := 1, slip := one_pos } }

theorem separated_values :
    mixtureCriticalSlip separatingRig = 1 ∧ separatingRig.d.V = 1 ∧
    Rail.criticalSlip separatingRig = 11/9 := by
  refine ⟨?_,rfl,Rail.mismatch_critical⟩
  change mixtureCriticalSlip Rail.mismatchRig = 1
  rw [mixtureCriticalSlip,mean_formula,(Rail.mismatch_state false).2.2,
    (Rail.mismatch_state true).2.2]
  norm_num [Rail.drift,Rail.mismatchRig,Rail.mismatchDrive]

theorem separated_laws :
    let s := separatingRig
    Flow.CoupledLaw (mesh s f c) (loads s f c) (domain s c) ∧
    Flow.Distribution (mesh s f c) (loads s f c) (domain s c) ∧
    MixtureLaw s f c ∧ ¬SecondLaw s f c := by
  refine ⟨law _ _ _,distribution _ _ _,?_,?_⟩
  · rw [mixture_law_iff,separated_values.1,separated_values.2.1]
  rw [second_law_iff,separated_values.2.2,separated_values.2.1]
  norm_num

theorem mismatch_laws :
    let s := Rail.mismatchRig
    Flow.CoupledLaw (mesh s f c) (loads s f c) (domain s c) ∧
    Flow.Distribution (mesh s f c) (loads s f c) (domain s c) ∧
    ¬MixtureLaw s f c ∧ ¬SecondLaw s f c := by
  have he : mixtureCriticalSlip Rail.mismatchRig = 1 := separated_values.1
  have hn : ¬MixtureLaw Rail.mismatchRig f c := by
    rw [mixture_law_iff,he]
    norm_num [Rail.mismatchRig,Rail.mismatchDrive]
  exact ⟨law _ _ _,distribution _ _ _,hn,fun h => hn (mixture_of_streams _ _ _ h)⟩

theorem threshold_laws :
    SecondLaw Rail.thresholdRig f c ∧ MixtureLaw Rail.thresholdRig f c := by
  have h := second_law Rail.thresholdRig f c Rail.threshold_example.1.le
  exact ⟨h,mixture_of_streams _ _ _ h⟩

end Kasumi.Impact.Atlas.Rim
#print axioms Kasumi.Impact.Atlas.Rim.threshold_gap
#print axioms Kasumi.Impact.Atlas.Rim.threshold_order
#print axioms Kasumi.Impact.Atlas.Rim.separated_values
#print axioms Kasumi.Impact.Atlas.Rim.separated_laws
#print axioms Kasumi.Impact.Atlas.Rim.mismatch_laws
#print axioms Kasumi.Impact.Atlas.Rim.threshold_laws
