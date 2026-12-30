import ImpactFluid

/-! Profiles on the left-going acoustic family of a stiffened gas.
Pressure P is effective. The specific energy also includes the stiffening
and energy offsets. The positive sound-speed condition excludes vacuum. -/
noncomputable section
namespace Kasumi.Impact.Fan
open Coupled Filter Topology

def xi (x t : ℝ) (z : X) := (z 1 - x) / (z 0 - t)

variable (a : Fluid) (u : ℝ)

def head := u - a.c
def beta := (a.g.γ - 1) / (a.g.γ + 1)
def slope := 2 / (a.g.γ + 1)
def C (s : ℝ) := a.c - beta a * (s - head a u)
def v (s : ℝ) := s + C a u s
def ratio (s : ℝ) := C a u s / a.c
def rho (s : ℝ) := a.ρ * ratio a u s ^ (2 / (a.g.γ - 1))
def P (s : ℝ) := a.P * ratio a u s ^ (2 * a.g.γ / (a.g.γ - 1))
def e (s : ℝ) := (P a u s / (a.g.γ - 1) + a.g.pInf) / rho a u s + a.g.q
def scale (s : ℝ) := a.ρ / rho a u s

theorem beta_pos : 0 < beta a := by
  have h := a.g.exponent
  exact div_pos (sub_pos.mpr h) (by linarith)

theorem slope_pos : 0 < slope a := by
  exact div_pos (by norm_num) (by linarith [a.g.exponent])

theorem slope_eq : 1 - beta a = slope a := by
  have h : 0 < a.g.γ + 1 := by linarith [a.g.exponent]
  unfold beta slope
  field_simp
  ring

theorem C_decreasing : StrictAnti (C a u) := by
  intro s r h
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left (sub_lt_sub_right h _) (beta_pos a)) _

theorem acoustic (s : ℝ) : v a u s - C a u s = s := add_sub_cancel_right _ _

theorem invariant (s : ℝ) :
    v a u s + 2 * C a u s / (a.g.γ - 1) = u + 2 * a.c / (a.g.γ - 1) := by
  have h := sub_pos.mpr a.g.exponent
  have k : 0 < a.g.γ + 1 := by linarith [a.g.exponent]
  unfold v C beta head
  field_simp
  ring

variable {s : ℝ}

theorem ratio_pos (hc : 0 < C a u s) : 0 < ratio a u s := div_pos hc a.c_pos

theorem rho_pos (hc : 0 < C a u s) : 0 < rho a u s :=
  mul_pos a.density (Real.rpow_pos_of_pos (ratio_pos a u hc) _)

theorem P_pos (hc : 0 < C a u s) : 0 < P a u s :=
  mul_pos a.P_pos (Real.rpow_pos_of_pos (ratio_pos a u hc) _)

theorem sound (hc : 0 < C a u s) :
    rho a u s * C a u s ^ 2 = a.g.γ * P a u s := by
  have h := sub_pos.mpr a.g.exponent
  have he : 2 * a.g.γ / (a.g.γ - 1) = 2 / (a.g.γ - 1) + 2 := by
    field_simp
    ring
  rw [P,he,Real.rpow_add (ratio_pos a u hc),Real.rpow_two,rho]
  have hs : C a u s ^ 2 = ratio a u s ^ 2 * (a.A / a.ρ) := by
    rw [←a.c_sq,←mul_pow,ratio,div_mul_cancel₀ _ a.c_pos.ne']
  rw [hs,Fluid.A]
  have hr := a.density
  field_simp
  ring

theorem isentropic (hc : 0 < C a u s) :
    Real.log (P a u s) - a.g.γ * Real.log (rho a u s) =
      Real.log a.P - a.g.γ * Real.log a.ρ := by
  have h := ratio_pos a u hc
  rw [P,rho,Real.log_mul a.P_pos.ne' (Real.rpow_pos_of_pos h _).ne',
    Real.log_mul a.density.ne' (Real.rpow_pos_of_pos h _).ne',
    Real.log_rpow h,Real.log_rpow h]
  ring

theorem power_smooth {f : ℝ → ℝ} (hf : ContDiffAt ℝ 1 f s) (hp : 0 < f s) (b : ℝ) :
    ContDiffAt ℝ 1 (fun r => f r ^ b) s := by
  apply (((hf.log hp.ne').mul (contDiffAt_const (c := b))).exp).congr_of_eventuallyEq
  exact (hf.continuousAt.eventually (eventually_gt_nhds hp)).mono fun _ h =>
    Real.rpow_def_of_pos h _

theorem profile_smooth (hc : 0 < C a u s) :
    ContDiffAt ℝ 1 (v a u) s ∧ ContDiffAt ℝ 1 (rho a u) s ∧
    ContDiffAt ℝ 1 (P a u) s ∧ ContDiffAt ℝ 1 (e a u) s ∧
    ContDiffAt ℝ 1 (scale a u) s := by
  have hC : ContDiffAt ℝ 1 (C a u) s :=
    contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const))
  have hp := power_smooth (f := ratio a u) (hC.div_const a.c) (ratio_pos a u hc)
  have hr : ContDiffAt ℝ 1 (rho a u) s := contDiffAt_const.mul (hp _)
  have hP : ContDiffAt ℝ 1 (P a u) s := contDiffAt_const.mul (hp _)
  have hn := (rho_pos a u hc).ne'
  exact ⟨contDiffAt_id.add hC,hr,hP,
    (((hP.div_const _).add contDiffAt_const).div hr hn).add contDiffAt_const,
    contDiffAt_const.div hr hn⟩

theorem C_deriv (s : ℝ) : HasDerivAt (C a u) (-beta a) s := by
  simpa only [mul_one] using
    ((((hasDerivAt_id' s).sub_const (head a u)).const_mul (beta a)).const_sub a.c)

theorem v_deriv (s : ℝ) : HasDerivAt (v a u) (slope a) s := by
  exact ((hasDerivAt_id' s).add (C_deriv a u s)).congr_deriv
    (by rw [←sub_eq_add_neg,slope_eq])

theorem power_deriv (hc : 0 < C a u s) (r b : ℝ) :
    HasDerivAt (fun y => r * ratio a u y ^ b)
      (-(r * ratio a u s ^ b) * (beta a * b) / C a u s) s := by
  have h : HasDerivAt (ratio a u) (-beta a / a.c) s := (C_deriv a u s).div_const _
  have hp := ratio_pos a u hc
  have hL := (((h.log hp.ne').mul_const b).exp.const_mul r)
  refine (hL.congr_of_eventuallyEq ?_).congr_deriv ?_
  · exact (h.continuousAt.eventually (eventually_gt_nhds hp)).mono fun _ hy =>
      congrArg (r * ·) (Real.rpow_def_of_pos hy b)
  · rw [Real.rpow_def_of_pos hp]
    have he : -beta a / a.c / ratio a u s = -beta a / C a u s := by
      rw [ratio,div_div_div_cancel_right₀ a.c_pos.ne']
    rw [he]
    ring

theorem rho_deriv (hc : 0 < C a u s) :
    HasDerivAt (rho a u) (-rho a u s * slope a / C a u s) s := by
  have h := sub_pos.mpr a.g.exponent
  have k : 0 < a.g.γ + 1 := by linarith [a.g.exponent]
  have he : beta a * (2 / (a.g.γ - 1)) = slope a := by
    rw [beta,slope]
    field_simp
    ring
  rw [←he]
  exact power_deriv a u hc _ _

theorem P_deriv (hc : 0 < C a u s) :
    HasDerivAt (P a u) (-a.g.γ * P a u s * slope a / C a u s) s := by
  have h := sub_pos.mpr a.g.exponent
  have k : 0 < a.g.γ + 1 := by linarith [a.g.exponent]
  have he : beta a * (2 * a.g.γ / (a.g.γ - 1)) = a.g.γ * slope a := by
    rw [beta,slope]
    field_simp
    ring
  apply (power_deriv a u hc a.P (2 * a.g.γ / (a.g.γ - 1))).congr_deriv
  rw [he,P]
  ring

theorem pressure_deriv (hc : 0 < C a u s) :
    HasDerivAt (fun r => P a u r - a.g.pInf) (-rho a u s * C a u s * slope a) s := by
  apply ((P_deriv a u hc).sub_const _).congr_deriv
  rw [neg_mul,←sound a u hc]
  field_simp
  ring

theorem e_deriv (hc : 0 < C a u s) :
    HasDerivAt (e a u) (-(P a u s - a.g.pInf) * slope a /
      (rho a u s * C a u s)) s := by
  have hr := rho_pos a u hc
  have h := sub_pos.mpr a.g.exponent
  have hd := (((P_deriv a u hc).div_const (a.g.γ - 1)).add_const a.g.pInf).div
    (rho_deriv a u hc) hr.ne'
  apply (hd.add_const a.g.q).congr_deriv
  field_simp
  ring

theorem scale_deriv (hc : 0 < C a u s) :
    HasDerivAt (scale a u) (scale a u s * slope a / C a u s) s := by
  have hr := rho_pos a u hc
  apply ((hasDerivAt_const s a.ρ).div (rho_deriv a u hc) hr.ne').congr_deriv
  rw [scale]
  field_simp
  ring

end Kasumi.Impact.Fan
#print axioms Kasumi.Impact.Fan.beta_pos
#print axioms Kasumi.Impact.Fan.slope_pos
#print axioms Kasumi.Impact.Fan.slope_eq
#print axioms Kasumi.Impact.Fan.C_decreasing
#print axioms Kasumi.Impact.Fan.acoustic
#print axioms Kasumi.Impact.Fan.invariant
#print axioms Kasumi.Impact.Fan.ratio_pos
#print axioms Kasumi.Impact.Fan.rho_pos
#print axioms Kasumi.Impact.Fan.P_pos
#print axioms Kasumi.Impact.Fan.sound
#print axioms Kasumi.Impact.Fan.isentropic
#print axioms Kasumi.Impact.Fan.power_smooth
#print axioms Kasumi.Impact.Fan.profile_smooth
#print axioms Kasumi.Impact.Fan.C_deriv
#print axioms Kasumi.Impact.Fan.v_deriv
#print axioms Kasumi.Impact.Fan.power_deriv
#print axioms Kasumi.Impact.Fan.rho_deriv
#print axioms Kasumi.Impact.Fan.P_deriv
#print axioms Kasumi.Impact.Fan.pressure_deriv
#print axioms Kasumi.Impact.Fan.e_deriv
#print axioms Kasumi.Impact.Fan.scale_deriv
