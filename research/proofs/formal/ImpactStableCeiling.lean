import ImpactStableTraces
import ImpactRailRankOne

/-! Two competing upper bounds and their sharp joint limit at any pressure rise. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Stability
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope

variable (a : Fluid) {δ : ℝ} (hp : 0 < a.p) (hd : 0 < δ)

def ceiling (δ : ℝ) := min (δ*a.v δ/2) (a.scale δ*a.σ δ)

theorem mechanical :
    a.Z δ * (internal (a.post δ hd.le) - internal a -
      a.p*(a.ρ⁻¹ - (a.post δ hd.le).ρ⁻¹)) = δ*a.v δ/2 := by
  rw [energy_rise,add_sub_cancel_left,mul_sub,mul_div_cancel₀ _ (a.Z_pos hd.le).ne',
    mul_left_comm (a.Z δ),←neg_sub (a.post δ hd.le).ρ⁻¹,mul_neg,volume_jump,Fluid.input]
  ring

theorem thermal :
    a.Z δ * (temperature (a.post δ hd.le) *
        (entropy (a.post δ hd.le) 1 - entropy a 1)) = a.scale δ*a.σ δ := by
  rw [entropy_rise,div_one,temperature,a.post_P,←a.rho_s]
  simp only [Fluid.post,Fluid.scale,Fluid.level]
  have h := a.density
  have h' := a.r_pos hd.le
  have g := sub_pos.mpr a.g.exponent
  have c := a.g.capacity
  field_simp
  ring

theorem limit_eq : limit (traces a hp hd) (a.Z δ) = ceiling a δ := by
  rw [limit,room,mul_min_of_nonneg _ _ (a.Z_pos hd.le).le]
  simp only [traces,chart_station_energy,chart_pressure,chart_temperature]
  exact congrArg₂ min (mechanical a hd) (thermal a hd)

theorem positive_ceiling (hd : 0 < δ) : 0 < ceiling a δ :=
  lt_min (div_pos (mul_pos hd (a.v_pos hd)) two_pos) (mul_pos (a.scale_pos hd.le) (a.σ_pos hd))

def loss (hd : 0 < δ) (F : Plane → ℝ) :=
  a.Z δ * (F (thermalStation (a.post δ hd.le)) -
    F (Envelope.pair (a.post δ hd.le).ρ⁻¹ (entropy a 1)))

theorem loss_eq (F : Plane → ℝ) :
    loss a hd F = Envelope.heat (traces a hp hd) (a.Z δ) F := rfl

theorem interval (q : ℝ) :
    (∃ F, Envelope.Stable F ∧ Matches (traces a hp hd) F ∧ loss a hd F = q) ↔
      q ∈ Ioo 0 (ceiling a δ) := by
  simp_rw [loss_eq a hp hd]
  rw [exact_heat _ (a.Z_pos hd.le),limit_eq,mem_Ioo]

theorem chart_loss (hd : 0 < δ) : loss a hd (chart a.g) = a.heat δ :=
  thermal_jump a one_pos hd.le

end Kasumi.Impact.Atlas.Rail.Stability
#print axioms Kasumi.Impact.Atlas.Rail.Stability.mechanical
#print axioms Kasumi.Impact.Atlas.Rail.Stability.thermal
#print axioms Kasumi.Impact.Atlas.Rail.Stability.limit_eq
#print axioms Kasumi.Impact.Atlas.Rail.Stability.positive_ceiling
#print axioms Kasumi.Impact.Atlas.Rail.Stability.loss_eq
#print axioms Kasumi.Impact.Atlas.Rail.Stability.interval
#print axioms Kasumi.Impact.Atlas.Rail.Stability.chart_loss
