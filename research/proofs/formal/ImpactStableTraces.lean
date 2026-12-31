import ImpactThermalChart
import ImpactEnvelopeHeat

/-! The measured germs of a compressive stiffened-gas Hugoniot pair. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Stability
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope

variable (a : Fluid) {δ : ℝ} (hp : 0 < a.p) (hd : 0 < δ)

theorem decrease (hd : 0 < δ) :
    (a.post δ hd.le).ρ⁻¹ < a.ρ⁻¹ := inv_lt_inv₀ (a.post δ hd.le).density a.density |>.mpr
  (lt_mul_of_one_lt_right a.density (a.r_gt hd))

theorem warming (hd : 0 < δ) :
    entropy a 1 < entropy (a.post δ hd.le) 1 := by
  apply sub_pos.mp
  rw [entropy_rise,div_one]
  exact mul_pos (a.σ_pos hd) a.g.capacity

theorem distinct (hd : 0 < δ) : thermalStation a ≠ thermalStation (a.post δ hd.le) :=
  fun h => (decrease a hd).ne (congrArg (fun x : Plane => x 0) h.symm)

def traces (hp : 0 < a.p) (hd : 0 < δ) : Ends where
  L := thermalStation a
  R := thermalStation (a.post δ hd.le)
  up := chart a.g
  down := chart (a.post δ hd.le).g
  density := thermalStation_volume _
  compression := decrease a hd
  entropy := warming a hd
  left := chart_germ a hp
  right := chart_germ _ (add_pos hp hd)
  forward := by
    rw [chart_station_energy]
    exact chart_strict_support _ _ rfl (distinct a hd)
  backward := by
    rw [chart_station_energy]
    exact chart_strict_support _ _ rfl (Ne.symm (distinct a hd))

theorem chart_pressure : pval (chart a.g) (thermalStation a) = a.p := by
  simp only [pval,chart_station_gradient,Envelope.fst,Envelope.snd]
  ring

theorem chart_temperature : tval (chart a.g) (thermalStation a) = temperature a := by
  simp [tval,chart_station_gradient,Envelope.fst,Envelope.snd]

theorem total : jump (traces a hp hd) (a.Z δ) = a.input δ := by
  simp only [jump,traces,chart_station_energy,energy_rise,add_sub_cancel_left]
  exact mul_div_cancel₀ _ (a.Z_pos hd.le).ne'

end Kasumi.Impact.Atlas.Rail.Stability
#print axioms Kasumi.Impact.Atlas.Rail.Stability.decrease
#print axioms Kasumi.Impact.Atlas.Rail.Stability.warming
#print axioms Kasumi.Impact.Atlas.Rail.Stability.distinct
#print axioms Kasumi.Impact.Atlas.Rail.Stability.chart_pressure
#print axioms Kasumi.Impact.Atlas.Rail.Stability.chart_temperature
#print axioms Kasumi.Impact.Atlas.Rail.Stability.total
