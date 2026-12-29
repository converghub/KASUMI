import ImpactStorageFan

/-! Signed rates of change of the gas contribution in a fixed window.
For a shock the middle interval collapses. At exact matching the
reflected interface is absent. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled Wedge

def fanPart (i : Incident) (b : Load) :=
  if i.delta b < 0 then fanStorage i.post i.v (i.delta b) else 0

theorem middle_storage (i : Incident) (b : Load) (f : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    slice t (i.rear b * t) (i.tip b * t)
      (test 1 (Channel.caloric.flow (i.middle b f 0 0))) = t * fanPart i b := by
  by_cases hn : i.delta b < 0
  · rw [fanPart,if_pos hn,Incident.middle,if_pos hn,Incident.tip,if_pos hn,i.rear_fan b hn]
    exact fan_storage_slice i.post i.v f (i.range b) hn ht
  rw [fanPart,if_neg hn,Incident.tip,if_neg hn,slice_zero,mul_zero]

variable {S : Stack} (w : Window S)

def gasStartRate (S : Stack) :=
  S.gas.s * (energyDensity S.gas.post - energyDensity S.gas.a)

def gasEndRate (S : Stack) :=
  S.gas.rear S.liquid.load * energyDensity S.gas.post +
    fanPart S.gas S.liquid.load +
    (S.water.v - S.gas.tip S.liquid.load) * energyDensity (S.gas.out S.liquid.load)

theorem gas_start_storage :
    (initialGas w).sectionAt .caloric 1 w.start =
      -w.left * energyDensity S.gas.post + w.start * gasStartRate S := by
  simp only [initialGas,Row.sectionAt,Row.volume,still_pos,path_pos,sub_zero,zero_add,
    Stack.incident,Stack.air,Incident.before,Incident.incoming,slice_branch,gasStartRate]
  ring

theorem gas_end_storage :
    w.gas.sectionAt .caloric 1 w.finish =
      -w.left * energyDensity S.gas.post + w.finish * gasEndRate S := by
  rw [Window.gas,Incident.track]
  split
  · rename_i h
    have hm : energyDensity (S.gas.out S.liquid.load) = energyDensity S.gas.post :=
      congrArg (fun A : Body => A.ρ 0 * A.e 0)
        (S.gas.after_match S.liquid.load S.gasSignal 0 0 h)
    simp only [Row.sectionAt,Row.volume,still_pos,path_pos,sub_zero,zero_add,
      Incident.before,slice_branch,gasEndRate,hm,fanPart,Incident.tip,if_neg (not_lt.mpr h.ge)]
    ring
  simp only [Incident.packet,Row.sectionAt,Row.volume,still_pos,path_pos,sub_zero,zero_add,
    middle_storage _ _ _ (S.time_pos.trans w.late),Incident.before,Incident.after,slice_branch,
    gasEndRate]
  ring

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.middle_storage
#print axioms Kasumi.Impact.Film.gas_start_storage
#print axioms Kasumi.Impact.Film.gas_end_storage
