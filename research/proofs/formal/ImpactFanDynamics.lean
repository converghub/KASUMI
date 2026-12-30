import ImpactFanBulk

/-! Conservative momentum and total energy, including the reversible
pressure work and the density-dependent deformation. -/
noncomputable section
namespace Kasumi.Impact.Fan
open Coupled Finset

variable (a : Fluid) (u w x t : ℝ) {z : X}

theorem advected (ht : t < z 0) (hc : 0 < C a u (xi x t z))
    {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' (xi x t z)) :
    divergence (fun k y => mass (body a u w x t) k y * f (xi x t y)) z =
      rho a u (xi x t z) * C a u (xi x t z) * f' / (z 0 - t) := by
  let b := body a u w x t
  have h := regular a u w x t ht hc
  have hd : DifferentiableAt ℝ (fun y => f (xi x t y)) z :=
    hf.differentiableAt.comp z ((xi_smooth x t ht).differentiableAt le_rfl)
  rw [divergence]
  simp only [fun k => Chart.product (h.m k) hd k,sum_add_distrib,←mul_sum]
  change _ + f (xi x t z) * divergence (mass b) z = _
  rw [continuity a u w x t ht hc,mul_zero,add_zero,contraction a u w x t ht hf]

theorem traction_div (ht : t < z 0) (hc : 0 < C a u (xi x t z)) (i : Axis) :
    divergence (traction (body a u w x t) i) z =
      if i = 0 then rho a u (xi x t z) * C a u (xi x t z) * slope a / (z 0 - t) else 0 := by
  have hp := (pressure_deriv a u hc).neg
  have hs : divergence (traction (body a u w x t) i) z =
      dx i.succ (fun y => -(P a u (xi x t y) - a.g.pInf)) z := by
    rw [divergence,Fin.sum_univ_succ]
    have hzero : traction (body a u w x t) i 0 = fun _ => 0 := rfl
    simp only [hzero,traction_eq]
    have hh (k : Slot) : dx k (fun _ => 0) z = 0 := by simp [dx]
    simp only [apply_ite (dx _),ite_apply,hh,sum_ite_eq,mem_univ,if_true,zero_add]
    rfl
  rw [hs,profile_dx x t ht hp]
  fin_cases i <;> simp +decide [basis,Pi.single_apply,div_eq_mul_inv]

theorem impulse (ht : t < z 0) (hc : 0 < C a u (xi x t z)) (i : Axis) :
    divergence (momentum (body a u w x t) i) z = 0 := by
  let b := body a u w x t
  have h := regular a u w x t ht hc
  have hp : DifferentiableAt ℝ b.p z :=
    (pressure_deriv a u hc).differentiableAt.comp z ((xi_smooth x t ht).differentiableAt le_rfl)
  have htr (k : Slot) : DifferentiableAt ℝ (traction b i k) z := by
    cases k using Fin.cases with
    | zero => exact differentiableAt_const (0 : ℝ)
    | succ j =>
      rw [traction_eq]
      split
      · exact hp.neg
      · exact differentiableAt_const _
  have hd (k : Slot) : dx k (momentum b i k) z =
      dx k (fun y => mass b k y * b.v y i) z - dx k (traction b i k) z :=
    (along (h.p i k) k).unique
      ((along ((h.m k).mul (h.velocity i)) k).sub (along (htr k) k))
  have hv : HasDerivAt (fun s => axial (v a u s) w i)
      (if i = 0 then slope a else 0) (xi x t z) := by
    fin_cases i
    · exact v_deriv a u _
    · exact hasDerivAt_const _ (0 : ℝ)
    · exact hasDerivAt_const _ w
  change divergence (momentum b i) z = 0
  rw [divergence]
  simp only [hd,sum_sub_distrib]
  change divergence (fun k y => mass b k y * axial (v a u (xi x t y)) w i) z -
    divergence (traction b i) z = 0
  rw [advected a u w x t ht hc hv,traction_div a u w x t ht hc]
  split <;> simp

theorem thermal_work (ht : t < z 0) (hc : 0 < C a u (xi x t z)) :
    divergence (thermal (body a u w x t)) z = reversible (body a u w x t) z := by
  have h : thermal (body a u w x t) =
      fun k y => mass (body a u w x t) k y * e a u (xi x t y) := by
    funext k y
    cases k using Fin.cases <;> simp [thermal,body]
  rw [h,advected a u w x t ht hc (e_deriv a u hc),work a u w x t ht,
    mul_div_cancel₀ _ (mul_pos (rho_pos a u hc) hc).ne']
  rw [mul_div_assoc]
  rfl

theorem equations (ht : t < z 0) (hc : 0 < C a u (xi x t z)) :
    Equations (body a u w x t) z 0 0 := by
  have h := regular a u w x t ht hc
  refine ⟨h,rho_pos a u hc,le_rfl,le_rfl,continuity a u w x t ht hc,?_,?_,
    kinematics a u w x t ht hc⟩
  · intro i
    simp [impulse a u w x t ht hc]
  · have hP : (body a u w x t).P = fun _ _ _ => 0 := rfl
    rw [Coupled.transport h,stress_power]
    simp [thermal_work a u w x t ht hc,continuity a u w x t ht hc,impulse a u w x t ht hc,
      viscosity_zero,hP,contract]

end Kasumi.Impact.Fan
#print axioms Kasumi.Impact.Fan.advected
#print axioms Kasumi.Impact.Fan.traction_div
#print axioms Kasumi.Impact.Fan.impulse
#print axioms Kasumi.Impact.Fan.thermal_work
#print axioms Kasumi.Impact.Fan.equations
