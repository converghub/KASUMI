import ImpactRange

/-! Alternative measurements. A separate pressure rise fixes the exponent
by differencing secant moduli. A second thermometer can instead be placed
behind the first compression. -/
noncomputable section
namespace Kasumi.Impact

namespace Shot

def infer (o : Shot) (d' K' : ℝ) := 2 * (K'-o.K) / (d'-o.d) - 1
def deviation (o : Shot) (d' ε : ℝ) := 2 * ε / |d'-o.d|
def thermometer (o : Shot) (T : ℝ) := (o.K-o.d/2) / (o.d / (o.r * (T/o.θ) - 1) + o.d/2)

end Shot

variable {a b : Fluid} {o : Shot} {x : ℝ}

namespace Fits

theorem other (h : Fits o a) (x : ℝ) :
    a.K x = o.K + (a.g.γ + 1)/2*(x-o.d) := by
  rw [←h.secant,Fluid.K,Fluid.K,Fluid.B]
  ring

theorem infer (h : Fits o a) (hx : x ≠ o.d) :
    o.infer x (a.K x) = a.g.γ := by
  rw [Shot.infer,h.other,add_sub_cancel_left]
  field_simp [sub_ne_zero.mpr hx]

theorem two_shots (ha : Fits o a) (hb : Fits o b) (hx : x ≠ o.d) :
    a.K x = b.K x ↔ a = b := by
  refine ⟨fun e => ha.unique hb ?_,fun e => congrArg (fun y : Fluid => y.K x) e⟩
  rw [←ha.infer hx,←hb.infer hx,e]

theorem error (h : Fits o a) (hx : x ≠ o.d) (k : ℝ) :
    |o.infer x k - a.g.γ| = o.deviation x |k - a.K x| := by
  have e : o.infer x k - a.g.γ = 2 * (k - a.K x) / (x-o.d) := by
    rw [←h.infer hx,Shot.infer,Shot.infer]
    ring
  rw [e,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),Shot.deviation]

theorem error_iff (h : Fits o a) (hx : x ≠ o.d) (k ε : ℝ) :
    |k - a.K x| ≤ ε ↔ |o.infer x k - a.g.γ| ≤ o.deviation x ε := by
  rw [h.error hx,Shot.deviation,Shot.deviation,
    div_le_div_iff_of_pos_right (abs_pos.mpr (sub_ne_zero.mpr hx))]
  constructor <;> intro h₁ <;> linarith only [h₁]

theorem temperature_ratio (h : Fits o a) :
    o.r * (temperature (a.post o.d o.rise.le)/o.θ) - 1 = o.d/a.P := by
  have hp := a.P_pos
  have hr := a.r_pos o.rise.le
  have hv := a.g.capacity
  have hg := sub_pos.mpr a.g.exponent
  have hρ := a.density
  rw [←h.r,←h.warm,temperature,temperature,a.post_P]
  dsimp only [Fluid.post]
  field_simp
  ring

theorem thermometer (h : Fits o a) :
    o.thermometer (temperature (a.post o.d o.rise.le)) = a.g.γ := by
  have e : o.d / (o.d/a.P) = a.P := by field_simp [o.rise.ne',a.P_pos.ne']
  rw [Shot.thermometer,h.temperature_ratio,e,←h.secant,Fluid.K,Fluid.A,Fluid.B,
    div_eq_iff (add_pos a.P_pos (half_pos o.rise)).ne']
  ring

theorem two_temperatures (ha : Fits o a) (hb : Fits o b) :
    temperature (a.post o.d o.rise.le) = temperature (b.post o.d o.rise.le) ↔ a = b := by
  refine ⟨fun e => ha.unique hb ?_,by rintro rfl; rfl⟩
  rw [←ha.thermometer,←hb.thermometer,e]

/-- A calibrated sound speed is another measurement of K, at x = 0. -/
theorem sound (h : Fits o a) : o.infer 0 (o.ρ*a.c^2) = a.g.γ := by
  rw [←h.density,a.c_sq,mul_div_cancel₀ _ a.density.ne',
    show a.A = a.K 0 by simp [Fluid.K]]
  exact h.infer o.rise.ne

end Fits

theorem energy_rise (a : Fluid) {d : ℝ} (hd : 0 ≤ d) :
    internal (a.post d hd) = internal a + a.input d / a.Z d := by
  have hv : a.s d - a.v d = a.s d / a.r d :=
    (eq_div_iff (a.r_pos hd).ne').mpr (by rw [mul_comm,a.mass hd])
  have hr := a.s_pos hd
  have hu := a.r_pos hd
  have ha := a.density
  rw [internal,internal,a.post_P,←a.source hd,←a.rho_s,hv]
  dsimp only [Fluid.post]
  field_simp
  ring

namespace Fits

theorem downstream (h : Fits o a) :
    internal (a.post o.d o.rise.le) = o.e + ((o.p + o.d/2)*o.piston)/o.Z := by
  rw [energy_rise,h.energy,Fluid.input,h.pressure,h.v,h.Z]

end Fits

end Kasumi.Impact
#print axioms Kasumi.Impact.Fits.other
#print axioms Kasumi.Impact.Fits.infer
#print axioms Kasumi.Impact.Fits.two_shots
#print axioms Kasumi.Impact.Fits.error
#print axioms Kasumi.Impact.Fits.error_iff
#print axioms Kasumi.Impact.Fits.temperature_ratio
#print axioms Kasumi.Impact.Fits.thermometer
#print axioms Kasumi.Impact.Fits.two_temperatures
#print axioms Kasumi.Impact.Fits.sound
#print axioms Kasumi.Impact.energy_rise
#print axioms Kasumi.Impact.Fits.downstream
