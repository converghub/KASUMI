import ImpactFluid

/-! Conservative and entropy-admissible fronts. Either direction is allowed
on a fixed, positive coordinate normal. Only the common value of the transverse
velocity enters the conservative jumps. -/
noncomputable section
namespace Kasumi.Impact
open Coupled NormalTrace

variable (a : Fluid) {d ε : ℝ}

namespace Fluid

def state (u w : ℝ) : State Axis := ⟨a.ρ,a.P,axial u w,a.density,a.P_pos⟩

end Fluid

theorem axis_norm : (∑ i, (axis i)^2) = 1 := by
  simpa only [PhaseAffine.dot, ←sq] using axis_unit

namespace Fluid

theorem normal (u w : ℝ) : NormalTrace.u axis (a.state u w) = u :=
  axial_normal _ _

theorem norm_sq (u w : ℝ) : (∑ i, ((a.state u w).v i)^2) = u^2 + w^2 := by
  simp [state,axial,Fin.sum_univ_three,Contact.last3]

theorem mach (u w : ℝ) :
    FrontHeat.mach a.g (a.state u w) = Real.sqrt (u^2 + w^2) / a.c := by
  unfold FrontHeat.mach
  rw [norm_sq]
  change Real.sqrt (a.ρ * _ / a.A) = _
  rw [c,←Real.sqrt_div (by positivity)]
  congr 1
  rw [div_div_eq_mul_div,mul_comm]

theorem mass_up (d ε u w : ℝ) :
    j axis (u + ε*a.s d) (a.state u w) = -ε*a.Z d := by
  rw [j,normal]
  change a.ρ * _ = _
  rw [←a.rho_s]
  ring

theorem mass_down (hd : 0 ≤ d) (ε u w : ℝ) :
    j axis (u + ε*a.s d) ((a.post d hd).state (u + ε*a.v d) w) = -ε*a.Z d := by
  rw [j,normal]
  change a.ρ * a.r d * _ = _
  rw [←a.rho_s]
  linear_combination -ε * a.ρ * a.mass hd

theorem pressure_step (hd : 0 ≤ d) (hε : ε^2 = 1) :
    (-ε*a.Z d)*(ε*a.v d) = -d := by
  rw [show (-ε*a.Z d)*(ε*a.v d) = -ε^2 * (a.Z d*a.v d) by ring,hε,a.Zv hd]
  ring

theorem energy_rate (D u w : ℝ) :
    (NormalTrace.u axis (a.state u w) - D) * energy a.g.γ (a.state u w) +
      (a.state u w).p * NormalTrace.u axis (a.state u w) =
      (u-D) * a.P/(a.g.γ-1) + j axis D (a.state u w) * (u^2 + w^2)/2 + a.P*u := by
  rw [energy,norm_sq,j,normal]
  simp only [state]
  ring

theorem work_identity (hd : 0 ≤ d) : a.s d * d = a.v d * a.K d := by
  calc
    _ = a.s d * (a.Z d * a.v d) := by rw [a.Zv hd]
    _ = a.v d * (a.Z d * a.s d) := by ring
    _ = _ := by rw [a.Zs hd]

theorem power_identity (hd : 0 ≤ d) (hε : ε^2 = 1) (u w : ℝ) :
    (u-(u+ε*a.s d)) * a.P/(a.g.γ-1) + (-ε*a.Z d) * (u^2 + w^2)/2 + a.P*u =
    (u+ε*a.v d-(u+ε*a.s d)) * (a.P+d)/(a.g.γ-1) +
      (-ε*a.Z d) * ((u+ε*a.v d)^2 + w^2)/2 + (a.P+d)*(u+ε*a.v d) := by
  have h := a.work_identity hd
  unfold Fluid.K Fluid.A Fluid.B at h
  have t := sub_pos.mpr a.g.exponent
  have m : (-ε*a.Z d) * ((u+ε*a.v d)^2 + w^2) =
      (-ε*a.Z d) * (u^2 + w^2) - d*(2*u + ε*a.v d) := by
    linear_combination (2*u + ε*a.v d) * a.pressure_step hd hε
  rw [m]
  apply mul_left_cancel₀ t.ne'
  simp only [mul_add, mul_div_cancel₀ _ t.ne']
  linear_combination ε * h

theorem rh (hd : 0 ≤ d) (hε : ε^2 = 1) (u w : ℝ) :
    FrontHeat.RH a.g axis (u+ε*a.s d) (a.state u w)
      ((a.post d hd).state (u+ε*a.v d) w) := by
  apply FrontHeat.equivalent.mpr
  refine ⟨by rw [a.mass_up,a.mass_down],fun i => ?_,?_⟩
  · rw [a.mass_up,a.mass_down]
    change -ε * a.Z d * axial u w i + a.P * axis i =
      -ε * a.Z d * axial (u+ε*a.v d) w i + (a.post d hd).P * axis i
    rw [post_P]
    fin_cases i <;> simp [axis,axial,Contact.last3]
    linarith only [a.pressure_step hd hε]
  · rw [a.energy_rate]
    have h := (a.post d hd).energy_rate (u+ε*a.s d) (u+ε*a.v d) w
    rw [a.mass_down,post_P] at h
    rw [a.mass_up]
    exact (a.power_identity hd hε u w).trans h.symm

end Fluid

theorem swap {g : StiffPhase.EOS} {a b : State Axis} {s : ℝ}
    (h : FrontHeat.RH g axis s a b) : FrontHeat.RH g axis s b a :=
  ⟨h.mass.symm,fun i => (h.momentum i).symm, h.energyFlux.symm⟩

namespace Fluid

theorem forward (hd : 0 < d) (u w : ℝ) :
    FrontHeat.Oriented a.g axis (u+a.s d)
      ((a.post d hd.le).state (u+a.v d) w) (a.state u w) := by
  have h := a.rh hd.le (show (1:ℝ)^2 = 1 by norm_num) u w
  have hj := a.mass_up d 1 u w
  simp only [one_mul, neg_mul] at h hj
  refine Or.inr ⟨FrontHeat.reverse_rh (swap h),by simpa only [Pi.neg_apply,neg_sq] using axis_norm,
    Or.inl ⟨?_,?_⟩⟩
  · change a.P < (a.post d hd.le).P
    rw [post_P]
    exact lt_add_of_pos_right _ hd
  rw [FrontHeat.reverse_j,hj,neg_neg]
  exact a.Z_pos hd.le

theorem backward (hd : 0 < d) (u w : ℝ) :
    FrontHeat.Oriented a.g axis (u-a.s d) (a.state u w)
      ((a.post d hd.le).state (u-a.v d) w) := by
  have h := a.rh hd.le (show (-1:ℝ)^2 = 1 by norm_num) u w
  have hj := a.mass_up d (-1) u w
  simp only [neg_one_mul,←sub_eq_add_neg,neg_neg,one_mul] at h hj
  refine Or.inl ⟨h,axis_norm,Or.inl ⟨?_,hj.symm ▸ a.Z_pos hd.le⟩⟩
  change a.P < (a.post d hd.le).P
  rw [post_P]
  exact lt_add_of_pos_right _ hd

theorem into_rest (hd : 0 < d) (w : ℝ) :
    FrontHeat.Oriented a.g axis (a.s d)
      ((a.post d hd.le).state (a.v d) w) (a.state 0 w) := by
  simpa only [zero_add] using a.forward hd 0 w

end Fluid

end Kasumi.Impact
#print axioms Kasumi.Impact.axis_norm
#print axioms Kasumi.Impact.Fluid.normal
#print axioms Kasumi.Impact.Fluid.norm_sq
#print axioms Kasumi.Impact.Fluid.mach
#print axioms Kasumi.Impact.Fluid.mass_up
#print axioms Kasumi.Impact.Fluid.mass_down
#print axioms Kasumi.Impact.Fluid.pressure_step
#print axioms Kasumi.Impact.Fluid.energy_rate
#print axioms Kasumi.Impact.Fluid.work_identity
#print axioms Kasumi.Impact.Fluid.power_identity
#print axioms Kasumi.Impact.Fluid.rh
#print axioms Kasumi.Impact.swap
#print axioms Kasumi.Impact.Fluid.forward
#print axioms Kasumi.Impact.Fluid.backward
#print axioms Kasumi.Impact.Fluid.into_rest
