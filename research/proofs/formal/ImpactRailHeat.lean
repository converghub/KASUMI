import ImpactCalibration
import ImpactInterfaceShock

/-! Stiffened thermal law on both sides of the sliding interface. The
advected label h is the factor by which the reference heat capacity is
divided. Specific energy is independent of this label at fixed pressure
and density. The temperature and the entropy need not be. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine
open Real
open StiffPhase (EOS)

def adiabat (g : EOS) (h s τ : ℝ) := exp (s * h / g.cv - g.γ * log τ)

def thermalEOS (g : EOS) {h : ℝ} (hh : 0 < h) : Interface.Caloric where
  U := fun τ s => (adiabat g h s τ / (g.γ-1) + g.pInf) * τ + g.q
  increases := by
    intro τ hτ a b hab
    refine add_lt_add_right (mul_lt_mul_of_pos_right (add_lt_add_right
      (div_lt_div_of_pos_right ?_ (sub_pos.mpr g.exponent)) _) hτ) _
    exact exp_lt_exp.mpr (sub_lt_sub_right
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hab hh) g.capacity) _)

def entropy (a : Fluid) (h : ℝ) :=
  (log a.P - a.g.γ * log a.ρ) * a.g.cv / h

variable (a : Fluid) {h : ℝ} (hh : 0 < h)

include hh in
theorem entropy_scaled : entropy a h * h / a.g.cv = log a.P - a.g.γ * log a.ρ := by
  rw [entropy,div_mul_cancel₀ _ hh.ne',mul_div_cancel_right₀ _ a.g.capacity.ne']

include hh in
theorem resolve : adiabat a.g h (entropy a h) a.ρ⁻¹ = a.P := by
  rw [adiabat,entropy_scaled a hh,log_inv,mul_neg,sub_neg_eq_add,sub_add_cancel,
    exp_log a.P_pos]

theorem energy : (thermalEOS a.g hh).U a.ρ⁻¹ (entropy a h) = internal a := by
  simp only [thermalEOS,resolve a hh,internal,div_eq_mul_inv]

theorem caloric_derivative :
    HasDerivAt ((thermalEOS a.g hh).U a.ρ⁻¹) (temperature a * h) (entropy a h) := by
  have hu := (((((hasDerivAt_id' (entropy a h)).mul_const h).div_const a.g.cv).sub_const
    (a.g.γ * log a.ρ⁻¹)).exp)
  apply (((((hu.div_const (a.g.γ-1)).add_const a.g.pInf).mul_const a.ρ⁻¹).add_const
    a.g.q)).congr_deriv
  change adiabat a.g h (entropy a h) a.ρ⁻¹ * _ / _ * _ = _
  rw [resolve a hh,temperature]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem pressure_derivative :
    HasDerivAt (fun τ => (thermalEOS a.g hh).U τ (entropy a h)) (-a.p) a.ρ⁻¹ := by
  have hv := (hasDerivAt_log (inv_pos.mpr a.density).ne').const_mul a.g.γ
  have hu := (hv.const_sub (entropy a h * h / a.g.cv)).exp
  apply (((hu.div_const (a.g.γ-1)).add_const a.g.pInf).mul
    (hasDerivAt_id' a.ρ⁻¹) |>.add_const a.g.q).congr_deriv
  change adiabat a.g h (entropy a h) a.ρ⁻¹ * _ / _ * _ +
    (adiabat a.g h (entropy a h) a.ρ⁻¹ / _ + _) * _ = _
  rw [resolve a hh,Fluid.P]
  have ha := a.density
  have he := sub_pos.mpr a.g.exponent
  field_simp
  ring

variable {d : ℝ}

theorem entropy_rise (hd : 0 ≤ d) :
    entropy (a.post d hd) h - entropy a h = a.σ d * a.g.cv / h := by
  rw [entropy,entropy,a.post_P,Fluid.σ,Jump.entropy,a.ratio hd,Fluid.τ,
    log_div (add_pos_of_pos_of_nonneg a.P_pos hd).ne' a.P_pos.ne']
  simp only [Fluid.post,log_mul a.density.ne' (a.r_pos hd).ne']
  ring

include hh in
theorem adiabat_post (hd : 0 ≤ d) :
    adiabat a.g h (entropy a h) (a.post d hd).ρ⁻¹ = a.P * a.r d ^ a.g.γ := by
  rw [adiabat,entropy_scaled a hh,log_inv]
  change exp (_ - _ * -(log (a.ρ * a.r d))) = _
  rw [log_mul a.density.ne' (a.r_pos hd).ne',
    show log a.P - a.g.γ * log a.ρ - a.g.γ * -(log a.ρ + log (a.r d)) =
      log a.P + log (a.r d) * a.g.γ by ring,exp_add,exp_log a.P_pos,
    ←Real.rpow_def_of_pos (a.r_pos hd)]

theorem thermal_jump (hd : 0 ≤ d) :
    a.Z d * ((thermalEOS a.g hh).U (a.post d hd).ρ⁻¹ (entropy (a.post d hd) h) -
      (thermalEOS a.g hh).U (a.post d hd).ρ⁻¹ (entropy a h)) = a.heat d := by
  have hv : a.s d - a.v d = a.s d / a.r d :=
    (eq_div_iff (a.r_pos hd).ne').mpr (by rw [mul_comm,a.mass hd])
  have hr := a.r_pos hd
  have hg := sub_pos.mpr a.g.exponent
  have ha := a.density
  have hq : adiabat a.g h (entropy (a.post d hd) h) (a.post d hd).ρ⁻¹ = a.P + d :=
    (resolve (a.post d hd) hh).trans (a.post_P hd)
  rw [a.formula hd,hv,←a.rho_s]
  simp only [thermalEOS,hq,adiabat_post a hh hd]
  simp only [Fluid.post]
  field_simp
  ring

theorem reversible_jump (hd : 0 ≤ d) :
    a.Z d * ((thermalEOS a.g hh).U (a.post d hd).ρ⁻¹ (entropy a h) -
      (thermalEOS a.g hh).U a.ρ⁻¹ (entropy a h)) = a.work d := by
  have he : (thermalEOS a.g hh).U (a.post d hd).ρ⁻¹ (entropy (a.post d hd) h) =
      internal a + a.input d / a.Z d := (energy _ hh).trans (energy_rise a hd)
  have hu := thermal_jump a hh hd
  rw [he,mul_sub,mul_add,mul_div_cancel₀ _ (a.Z_pos hd).ne'] at hu
  rw [energy,Fluid.work]
  linarith only [hu]

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.entropy_scaled
#print axioms Kasumi.Impact.Atlas.Rail.resolve
#print axioms Kasumi.Impact.Atlas.Rail.energy
#print axioms Kasumi.Impact.Atlas.Rail.caloric_derivative
#print axioms Kasumi.Impact.Atlas.Rail.pressure_derivative
#print axioms Kasumi.Impact.Atlas.Rail.entropy_rise
#print axioms Kasumi.Impact.Atlas.Rail.adiabat_post
#print axioms Kasumi.Impact.Atlas.Rail.thermal_jump
#print axioms Kasumi.Impact.Atlas.Rail.reversible_jump
