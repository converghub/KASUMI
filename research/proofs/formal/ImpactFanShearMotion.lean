import ImpactFanShearBulk

/-! Transport of the deformation and mass with an arbitrary smooth
transverse velocity. Both use derivatives of the evolving fields. -/
noncomputable section
namespace Kasumi.Impact.Fan.Shear
open Coupled Finset

variable (a : Fluid) (u : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
  (x t : ℝ) {z : X}

include hf

theorem continuity (ht : t < z 0) (hc : 0 < C a u (xi x t z)) :
    divergence (mass (body a u f x t)) z = 0 := by
  have h₃ : dx 3 (mass (body a u f x t) 3) z = 0 := by
    have hd := hf.differentiable (by norm_num) (label a u x t z)
    have hr : DifferentiableAt ℝ (fun y => rho a u (xi x t y)) z :=
      (rho_deriv a u hc).differentiableAt.comp z ((xi_smooth x t ht).differentiableAt le_rfl)
    have hw : DifferentiableAt ℝ (fun y => f (label a u x t y)) z :=
      hd.comp z ((label_smooth a u x t ht hc).differentiableAt le_rfl)
    change dx 3 (fun y => rho a u (xi x t y) * f (label a u x t y)) z = 0
    rw [Chart.product hr hw,profile_dx x t ht (rho_deriv a u hc),
      carried_dx a u f x t ht hc hd,label_dx a u x t ht hc]
    simp +decide [basis,Pi.single_apply]
  have h₀ : dx 3 (mass (Fan.body a u 0 x t) 3) z = 0 := by
    change dx 3 (fun y => rho a u (xi x t y) * 0) z = 0
    simp [dx]
  have h := Fan.continuity a u 0 x t ht hc
  rw [divergence,Fin.sum_univ_four,h₀] at h
  rw [divergence,Fin.sum_univ_four,h₃]
  exact h

theorem stretch_eq (ht : t < z 0) (hc : 0 < C a u (xi x t z)) (i j : Axis) :
    stretch (grad (body a u f x t) z) ((body a u f x t).F z) i j =
      if i = 2 ∧ j = 0 then deriv f (label a u x t z)
      else stretch (grad (Fan.body a u 0 x t) z) ((Fan.body a u 0 x t).F z) i j := by
  have h : rho a u (xi x t z) / a.ρ * scale a u (xi x t z) = 1 := by
    rw [scale,div_mul_div_cancel₀ a.density.ne',div_self (rho_pos a u hc).ne']
  simp only [stretch,Fin.sum_univ_three,gradient a u f hf x t ht hc,Fan.gradient a u 0 x t ht]
  by_cases hi : i = 2
  · subst i
    fin_cases j <;> simp +decide [body,Fan.body,eye,mul_assoc,h]
  · simp +decide [body,Fan.body,hi]

theorem advect_shear (ht : t < z 0) (hc : 0 < C a u (xi x t z)) :
    advect (body a u f x t) z 2 0 = (body a u f x t).ρ z * deriv f (label a u x t z) := by
  let b := body a u f x t
  let g : Scalar := fun y => deriv f (label a u x t y)
  have h' : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv (n := 1)).mp hf |>.2.2
  have hd := h'.differentiable le_rfl (label a u x t z)
  have hg : DifferentiableAt ℝ g z :=
    hd.comp z ((label_smooth a u x t ht hc).differentiableAt le_rfl)
  have h₀ := differentiableAt_apply (𝕜 := ℝ) (0 : Slot) z
  have hk (k : Slot) : dF b k z 2 0 = z 0 * dx k g z + g z * basis k 0 := by
    have ht' : dx k (fun y => y 0) z = basis k 0 := by
      simp [dx,(hasFDerivAt_apply (𝕜 := ℝ) (0 : Slot) z).fderiv]
    change dx k (fun y => y 0 * g y) z = _
    rw [Chart.product h₀ hg,ht']
  have hc' : (∑ k, mass b k z * dx k g z) = 0 := carried a u f x t ht hc hd
  change (∑ k, mass b k z * dF b k z 2 0) = b.ρ z * g z
  simp only [hk,mul_add,sum_add_distrib,mul_left_comm (mass b _ z) (z 0),←mul_sum,hc',mul_zero,zero_add]
  rw [Fin.sum_univ_four]
  simp +decide [basis,Pi.single_apply,mass]

theorem kinematics (ht : t < z 0) (hc : 0 < C a u (xi x t z)) (i j : Axis) :
    advect (body a u f x t) z i j =
      (body a u f x t).ρ z * stretch (grad (body a u f x t) z) ((body a u f x t).F z) i j := by
  rw [stretch_eq a u f hf x t ht hc]
  by_cases h : i = 2 ∧ j = 0
  · rw [if_pos h,h.1,h.2]
    exact advect_shear a u f hf x t ht hc
  rw [if_neg h]
  let w := f (label a u x t z)
  have hd (k : Slot) : dF (body a u f x t) k z i j = dF (Fan.body a u w x t) k z i j := by
    simp only [body,dF,if_neg h]
    rfl
  have hm (k : Slot) : mass (body a u f x t) k z = mass (Fan.body a u w x t) k z :=
    (currents (frozen a u f x t z) k).1
  have hg : grad (Fan.body a u 0 x t) z = grad (Fan.body a u w x t) z := by
    funext r s
    rw [Fan.gradient a u 0 x t ht,Fan.gradient a u w x t ht]
  simp only [advect,hd,hm,hg]
  exact Fan.kinematics a u w x t ht hc i j

end Kasumi.Impact.Fan.Shear
#print axioms Kasumi.Impact.Fan.Shear.continuity
#print axioms Kasumi.Impact.Fan.Shear.stretch_eq
#print axioms Kasumi.Impact.Fan.Shear.advect_shear
#print axioms Kasumi.Impact.Fan.Shear.kinematics
