import ImpactBoundaryWork
import ImpactBoundaryExterior

/-! Independent check by differences of the endpoint energies.
The inflow cancels from the thermal rate of the gas in its own frame.
The formula for incident and reflected compressions follows from mass
and specific internal energy jumps, even at an exact match. -/
noncomputable section
namespace Kasumi.Impact.Boundary
open Coupled Wedge Film

theorem shock_rate (A : Fluid) {q : ℝ} (hq : 0 ≤ q) :
    (A.s q - A.v q) * energyDensity (A.post q hq) - A.s q * energyDensity A =
      A.input q := by
  have hm : (A.s q - A.v q) * (A.post q hq).ρ = A.Z q := by
    change (A.s q - A.v q) * (A.ρ * A.r q) = _
    rw [mul_comm,mul_assoc,A.mass hq,A.rho_s]
  rw [energyDensity,energyDensity,←mul_assoc,hm,←mul_assoc (A.s q) A.ρ,
    mul_comm (A.s q) A.ρ,A.rho_s,energy_rise,mul_add,mul_div_cancel₀ _ (A.Z_pos hq).ne',
    add_sub_cancel_left]

theorem reflected_rate (I : Incident) (L : Load) :
    (I.rear L - I.v) * energyDensity I.post +
      fanPart I L + (I.velocity L - I.tip L) * energyDensity (I.out L) = thermalRate I L := by
  rw [thermalRate]
  split
  · rename_i hn
    rw [fanRate,if_pos hn,fanPart,if_pos hn,I.rear_fan L hn,I.speed_fan L hn.le,
      Incident.tip,if_pos hn,Fan.head,Fan.tail]
    ring
  rename_i hn
  have hc := le_of_not_gt hn
  rw [fanPart,if_neg hn,Incident.tip,if_neg hn,I.speed_shock L hc,Incident.rear,Incident.rise,
    max_eq_right hc,Incident.out,dif_neg hn]
  linear_combination shock_rate I.post hc

theorem incident_storage (S : Stack) :
    gasStartRate S = supply S + S.gas.a.input S.gas.d := by
  have he : (S.gas.s-S.gas.v) * energyDensity S.gas.post - S.gas.s * energyDensity S.gas.a =
      S.gas.a.input S.gas.d := shock_rate S.gas.a S.gas.strong.le
  unfold gasStartRate supply
  linear_combination he

theorem reflected_storage (S : Stack) :
    gasEndRate S = supply S + thermalRate S.gas S.liquid.load := by
  have hv : S.water.v = S.gas.velocity S.liquid.load := S.gas.transmit_v S.liquid
  rw [gasEndRate,supply,hv]
  linear_combination reflected_rate S.gas S.liquid.load

theorem liquid_release (S : Stack) (hn : Release.Expanding S) :
    Release.releaseRate S = thermalRate S.water S.load := by
  unfold Release.Expanding at hn
  rw [Release.release_rate_integral hn,thermalRate,if_pos hn,fan_rate_integral _ _ hn]

variable (d : Setup) {S : Stack} (w : Window S)

/-- Endpoint storage in the same variables as the two-wave evaluator. -/
def storageTotal :=
  4 * (w.finish * gasEndRate S - w.start * gasStartRate S +
    S.arrive * S.liquid.input S.water.d +
    (w.finish-S.arrive) * (thermalRate S.water S.load + S.solid.p * S.speed)) + solidTotal d w

theorem storage_eq : Solution.storage d w = storageTotal d w := by
  rw [Solution.storage,storageTotal]
  split
  · rename_i hn
    rw [Release.storage,liquid_release S hn]
  rename_i hn
  rw [Film.storage,thermalRate,if_neg hn,Incident.rise,max_eq_right (le_of_not_gt hn)]

theorem ledger_storage (h : S.Oriented) :
    (Solution.ledger d w).last - (Solution.ledger d w).first = storageTotal d w :=
  (Solution.storage_change d w h).trans (storage_eq d w)

theorem direct_closure :
    storageTotal d w + exteriorTotal d w - workTotal w =
      4 * w.events + dragTotal d w + Solution.liquidTotal d w + solidTotal d w +
        Solution.slipTotal d w := by
  rw [storageTotal,exteriorTotal,workTotal,incident_storage,reflected_storage,elapsed,supply]
  ring

theorem field_closure (h : S.Oriented) :
    storageTotal d w + exteriorTotal d w - workTotal w = ∑ j, Solution.heating d w ones j := by
  rw [direct_closure,Solution.totals d w h,Solution.entries d w h,Fin.sum_univ_five]
  rfl

theorem storage_reduced :
    storageTotal d w = 4 * (elapsed w * supply S + w.events) + workTotal w + solidTotal d w := by
  rw [storageTotal,incident_storage,reflected_storage,workTotal,elapsed]
  ring

end Kasumi.Impact.Boundary
#print axioms Kasumi.Impact.Boundary.shock_rate
#print axioms Kasumi.Impact.Boundary.reflected_rate
#print axioms Kasumi.Impact.Boundary.incident_storage
#print axioms Kasumi.Impact.Boundary.reflected_storage
#print axioms Kasumi.Impact.Boundary.liquid_release
#print axioms Kasumi.Impact.Boundary.storage_eq
#print axioms Kasumi.Impact.Boundary.ledger_storage
#print axioms Kasumi.Impact.Boundary.direct_closure
#print axioms Kasumi.Impact.Boundary.field_closure
#print axioms Kasumi.Impact.Boundary.storage_reduced
