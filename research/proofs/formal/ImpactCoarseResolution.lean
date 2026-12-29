import ImpactCoarseWeak

/-! A weak-front resolution criterion for the worst normal projection
excess in one band. The reference heat is that produced as this same
shock sweeps one unit of axial length, per unit transverse area. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Film Filter
open scoped Topology

variable (a : Fluid) (H : ℝ → ℝ)

def relativeExcess (d : ℝ) := pressurePeak a d * H d / sweepHeat a d

theorem critical_scale {h : ℝ} :
    Tendsto (relativeExcess a H) (𝓝[>] 0) (𝓝 (3*a.A/(2*(a.g.γ+1))*h)) ↔
    Tendsto (fun d => H d / d) (𝓝[>] (0:ℝ)) (𝓝 h) := by
  have hp := a.A_pos
  have hg := zero_lt_one.trans a.g.exponent
  have ht : 0 < 3*a.A/(2*(a.g.γ+1)) := by positivity
  constructor
  · intro he
    have hl := he.div (scaled_ratio a) ht.ne'
    rw [mul_div_cancel_left₀ _ ht.ne'] at hl
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin] with d hd
    have hd' : 0 < d := hd
    have hv : 0 < sweepHeat a d := div_pos (a.heat_pos hd') (a.s_pos hd'.le)
    have hu : 0 < pressurePeak a d := by
      have hr := root_pressure_pos a hd'.le
      unfold pressurePeak
      positivity
    unfold relativeExcess
    field_simp
    ring
  intro he
  apply ((scaled_ratio a).mul he).congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hd' : 0 < d := hd
  have hv : 0 < sweepHeat a d := div_pos (a.heat_pos hd') (a.s_pos hd'.le)
  unfold relativeExcess
  field_simp
  ring

theorem vanishing_relative :
    Tendsto (relativeExcess a H) (𝓝[>] 0) (𝓝 0) ↔
    Tendsto (fun d => H d / d) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simpa only [mul_zero] using critical_scale a H (h := 0)

theorem incident_resolution (d : Setup) {S : Stack} (w : Window S) (b i : Bool)
    (h : S.Oriented) {t : ℝ} (ht : w.start < t) (he : t < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ L : ℝ, 0 < L → L ≤ ε →
      IsGreatest (singleBand (stateAt d w b i t) w.left (S.gas.s*t) 0 L)
        (pressurePeak S.gas.a S.gas.d * L) := by
  simpa only [pressure_peak] using incident_sharp d w b i h ht he

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.critical_scale
#print axioms Kasumi.Impact.Coarse.vanishing_relative
#print axioms Kasumi.Impact.Coarse.incident_resolution
