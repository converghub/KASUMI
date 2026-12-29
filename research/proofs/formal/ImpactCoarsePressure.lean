import ImpactCoarseContact
import ImpactBounds

/-! Express the optimal per-volume coefficient directly in pressure
variables. Density cancels exactly. The rationalized expression avoids
subtracting nearly equal roots at weak shocks. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Real Filter
open scoped Topology

def rootPressure (a : Fluid) (d : ℝ) := √(a.K d) + √(a.K d - d)
def pressurePeak (a : Fluid) (d : ℝ) := d^2 / (2 * rootPressure a d ^ 2)
def sweepHeat (a : Fluid) (d : ℝ) := a.heat d / a.s d

theorem pressure_algebra {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (d : ℝ) :
    (p^2 * (q/r)^2) * p^2 / (p * (q/r) + p)^2 * (d/(p*q))^2 / 2 =
    d^2 / (2 * (q+r)^2) := by
  rw [show p * (q/r) + p = p * (q+r) / r by field_simp; ring]
  field_simp
  ring

theorem pressure_peak (I : Incident) :
    peak (compressionFront I) = pressurePeak I.a I.d := by
  let a := I.a
  let d := I.d
  have hd : 0 ≤ d := I.strong.le
  have hp := Real.sqrt_pos_of_pos a.density
  have hq := Real.sqrt_pos_of_pos (a.K_pos hd)
  have hr := Real.sqrt_pos_of_pos (sub_pos.mpr (a.K_gt hd))
  have he := pressure_algebra hp hq hr d
  rw [Real.sq_sqrt a.density.le,div_pow,Real.sq_sqrt (a.K_pos hd).le,
    Real.sq_sqrt (sub_nonneg.mpr (a.K_gt hd).le)] at he
  change a.ρ * a.r d * a.ρ / (√(a.ρ * a.r d) + √a.ρ)^2 * (a.v d - 0)^2 / 2 = _
  rw [sub_zero,Real.sqrt_mul a.density.le,Fluid.v,Fluid.Z,Real.sqrt_mul a.density.le,
    Fluid.r,Real.sqrt_div (a.K_pos hd).le]
  exact he

theorem incident_units (I : Incident) :
    (compressionFront I).a = I.a.ρ * I.a.r I.d ∧
    (compressionFront I).u - (compressionFront I).v = I.d / I.Z ∧
    0 < peak (compressionFront I) := by
  refine ⟨rfl,sub_zero _,peak_positive _ ?_⟩
  exact I.pos.ne'

variable (a : Fluid) {d : ℝ}

theorem root_pressure_pos (hd : 0 ≤ d) : 0 < rootPressure a d :=
  add_pos (Real.sqrt_pos_of_pos (a.K_pos hd)) (Real.sqrt_pos_of_pos (sub_pos.mpr (a.K_gt hd)))

theorem peak_root_form (hd : 0 ≤ d) :
    pressurePeak a d = (√(a.K d) - √(a.K d - d))^2 / 2 := by
  have hp := root_pressure_pos a hd
  have he : (√(a.K d) - √(a.K d - d)) * rootPressure a d = d := by
    unfold rootPressure
    linear_combination Real.sq_sqrt (a.K_pos hd).le -
      Real.sq_sqrt (sub_nonneg.mpr (a.K_gt hd).le)
  rw [pressurePeak,(eq_div_iff hp.ne').mpr he,div_pow]
  ring

theorem oblique_pressure (I : Incident) {H : ℝ} (hh : 0 < H) :
    jumpCost (compressionFront I) H H = H * I.d^2 / (2 * (2*I.a.K I.d - I.d)) := by
  have hd := I.strong
  have ha := I.a.density
  have hk := I.a.K_pos hd.le
  have hl := sub_pos.mpr (I.a.K_gt hd.le)
  have hv : 0 < 2*I.a.K I.d - I.d := by linarith only [hk,hl]
  change I.a.ρ * I.a.r I.d * H * (I.a.ρ * H) /
    (I.a.ρ * I.a.r I.d * H + I.a.ρ * H) * (I.a.v I.d - 0)^2 / 2 = _
  rw [sub_zero,Fluid.v,div_pow,I.a.Z_sq hd.le,Fluid.r]
  have he : I.a.ρ * (I.a.K I.d / (I.a.K I.d - I.d)) * H + I.a.ρ * H =
      I.a.ρ * H * (2*I.a.K I.d - I.d) / (I.a.K I.d - I.d) := by field_simp; ring
  rw [he]
  field_simp
  ring

theorem peak_quadratic :
    Tendsto (fun d : ℝ => pressurePeak a d / d^2) (𝓝[>] 0) (𝓝 (1/(8*a.A))) := by
  have hK : a.K 0 = a.A := by simp [Fluid.K]
  have hp := root_pressure_pos a (show (0:ℝ) ≤ 0 from le_rfl)
  have hs : ContinuousAt (rootPressure a) 0 := by unfold rootPressure Fluid.K; fun_prop
  have hc : ContinuousAt (fun d => 1/(2*rootPressure a d^2)) 0 :=
    continuousAt_const.div (continuousAt_const.mul (hs.pow 2)) (by positivity)
  have he : 1/(2*rootPressure a 0^2) = 1/(8*a.A) := by
    rw [rootPressure,hK,sub_zero,←two_mul,mul_pow,Real.sq_sqrt a.A_pos.le]
    ring
  rw [←he]
  apply hc.continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hd' : 0 < d := hd
  have hl := root_pressure_pos a hd'.le
  unfold pressurePeak
  field_simp

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.pressure_algebra
#print axioms Kasumi.Impact.Coarse.pressure_peak
#print axioms Kasumi.Impact.Coarse.incident_units
#print axioms Kasumi.Impact.Coarse.root_pressure_pos
#print axioms Kasumi.Impact.Coarse.peak_root_form
#print axioms Kasumi.Impact.Coarse.oblique_pressure
#print axioms Kasumi.Impact.Coarse.peak_quadratic
