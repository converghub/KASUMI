import ImpactFanProfile
import ImpactPulse

/-! The self-similar fan as a three-dimensional continuum body. The
deformation is relative to the initial density. The derivatives below act
on the actual Eulerian currents on the open positive-speed domain. -/
noncomputable section
namespace Kasumi.Impact.Fan
open Coupled Finset

variable (a : Fluid) (u w x t : ℝ) {z : X}

def body : Body where
  ρ := fun y => rho a u (xi x t y)
  p := fun y => P a u (xi x t y) - a.g.pInf
  e := fun y => e a u (xi x t y)
  θ := fun y => P a u (xi x t y) / ((a.g.γ - 1) * rho a u (xi x t y)) / a.g.cv
  v := fun y => axial (v a u (xi x t y)) w
  F := fun y i j => if i = 0 ∧ j = 0 then scale a u (xi x t y) else eye i j
  μ := fun _ => 0
  ζ := fun _ => 0
  q := fun _ => 0
  W := fun _ => 0
  P := fun _ _ _ => 0
  solid := false

theorem stress_eq (z : X) (i j : Axis) :
    stress (body a u w x t) z i j = if i = j then -(body a u w x t).p z else 0 := by
  simp [stress,body,elastic]

theorem viscosity_zero (z : X) : viscosity (body a u w x t) z = 0 := by
  simp [viscosity,diss,body]

theorem temperature (hc : 0 < C a u (xi x t z)) : 0 < (body a u w x t).θ z :=
  div_pos (div_pos (P_pos a u hc)
    (mul_pos (sub_pos.mpr a.g.exponent) (rho_pos a u hc))) a.g.capacity

theorem gas (hc : 0 < C a u (xi x t z)) :
    Seam.Gas a.g (body a u w x t) z
      ⟨rho a u (xi x t z),P a u (xi x t z),axial (v a u (xi x t z)) w,
        rho_pos a u hc,P_pos a u hc⟩ := by
  refine ⟨rfl,rfl,rfl,rfl,?_,rfl,stress_eq a u w x t z,rfl⟩
  simp only [body,e,FrontHeat.U,mul_add,mul_div_cancel₀ _ (rho_pos a u hc).ne']

theorem entropy (hc : 0 < C a u (xi x t z)) (ν : Vec) :
    StiffPhase.s a.g (NormalTrace.localState ν
      ⟨rho a u (xi x t z),P a u (xi x t z),axial (v a u (xi x t z)) w,
        rho_pos a u hc,P_pos a u hc⟩) =
    StiffPhase.s a.g (NormalTrace.localState ν
      ⟨a.ρ,a.P,axial u w,a.density,a.P_pos⟩) :=
  congrArg (a.g.cv * ·) (isentropic a u hc)

theorem jac_eq (z : X) : jac ((body a u w x t).F z) = scale a u (xi x t z) := by
  simp +decide [jac,Matrix.det_fin_three,body,eye]

theorem volume (hc : 0 < C a u (xi x t z)) :
    0 < jac ((body a u w x t).F z) ∧
    (body a u w x t).ρ z * jac ((body a u w x t).F z) = a.ρ := by
  rw [jac_eq,scale]
  exact ⟨div_pos a.density (rho_pos a u hc),
    mul_div_cancel₀ _ (rho_pos a u hc).ne'⟩

theorem xi_smooth (ht : t < z 0) : ContDiffAt ℝ 1 (xi x t) z :=
  ((contDiff_apply ℝ ℝ (1 : Slot)).contDiffAt.sub contDiffAt_const).div
    ((contDiff_apply ℝ ℝ (0 : Slot)).contDiffAt.sub contDiffAt_const) (sub_pos.mpr ht).ne'

theorem xi_dx (ht : t < z 0) (k : Slot) :
    dx k (xi x t) z = (basis k 1 - xi x t z * basis k 0) / (z 0 - t) := by
  have coord (j : Slot) : HasDerivAt (fun r => ray k z r j) (basis k j) 0 := by
    simpa [ray] using ((hasDerivAt_id' (0 : ℝ)).mul_const (basis k j)).const_add (z j)
  have h := sub_pos.mpr ht
  have h₀ := (coord 0).sub_const t
  have h₁ := (coord 1).sub_const x
  have d := h₁.div h₀ (by simpa only [ray_zero] using h.ne')
  rw [(along ((xi_smooth x t ht).differentiableAt le_rfl) k).unique d,ray_zero,xi]
  field_simp
  exact Or.inl (sq _).symm

theorem profile_dx (ht : t < z 0) {f : ℝ → ℝ} {f' : ℝ}
    (h : HasDerivAt f f' (xi x t z)) (k : Slot) :
    dx k (fun y => f (xi x t y)) z =
      f' * ((basis k 1 - xi x t z * basis k 0) / (z 0 - t)) := by
  have d := (xi_smooth x t ht).differentiableAt le_rfl
  rw [←xi_dx x t ht]
  exact (along (h.differentiableAt.comp z d) k).unique
    (h.comp_of_eq 0 (along d k) (by rw [ray_zero]))

theorem v_smooth (ht : t < z 0) (hc : 0 < C a u (xi x t z)) (i : Axis) :
    ContDiffAt ℝ 1 (fun y => (body a u w x t).v y i) z := by
  fin_cases i
  · exact (profile_smooth a u hc).1.comp z (xi_smooth x t ht)
  · exact contDiffAt_const (c := (0 : ℝ))
  · exact contDiffAt_const (c := w)

theorem F_smooth (ht : t < z 0) (hc : 0 < C a u (xi x t z)) (i j : Axis) :
    ContDiffAt ℝ 1 (fun y => (body a u w x t).F y i j) z := by
  by_cases h : i = 0 ∧ j = 0
  · simp only [body,if_pos h]
    exact (profile_smooth a u hc).2.2.2.2.comp z (xi_smooth x t ht)
  · simp only [body,if_neg h]
    exact contDiffAt_const

theorem traction_eq (i j : Axis) :
    traction (body a u w x t) i j.succ =
      if i = j then fun y => -(body a u w x t).p y else fun _ => 0 := by
  funext y
  simp only [traction,Fin.cases_succ,stress_eq]
  split <;> rfl

theorem smooth (ht : t < z 0) (hc : 0 < C a u (xi x t z)) :
    (∀ k, ContDiffAt ℝ 1 (mass (body a u w x t) k) z) ∧
    (∀ i k, ContDiffAt ℝ 1 (momentum (body a u w x t) i k) z) ∧
    (∀ k, ContDiffAt ℝ 1 (total (body a u w x t) k) z) ∧
    (∀ k, ContDiffAt ℝ 1 (thermal (body a u w x t) k) z) := by
  let b := body a u w x t
  obtain ⟨_,hr,hP,he,_⟩ := profile_smooth a u hc
  have hxi := xi_smooth x t ht
  have hv := v_smooth a u w x t ht hc
  have hr' : ContDiffAt ℝ 1 b.ρ z := hr.comp z hxi
  have hm (k : Slot) : ContDiffAt ℝ 1 (mass b k) z := by
    cases k using Fin.cases with
    | zero => exact hr'.mul (contDiffAt_const (c := 1))
    | succ j => exact hr'.mul (hv j)
  have ht' (i : Axis) (k : Slot) : ContDiffAt ℝ 1 (traction b i k) z := by
    cases k using Fin.cases with
    | zero => exact contDiffAt_const (c := (0 : ℝ))
    | succ j =>
      rw [traction_eq]
      split
      · exact ((hP.comp z hxi).sub contDiffAt_const).neg
      · exact contDiffAt_const
  have hq (i : Axis) (k : Slot) : ContDiffAt ℝ 1 (momentum b i k) z :=
    ((hm k).mul (hv i)).sub (ht' i k)
  have he' : ContDiffAt ℝ 1 b.e z := he.comp z hxi
  have hu (k : Slot) : ContDiffAt ℝ 1 (thermal b k) z := by
    refine ((hm k).mul he').add ?_
    cases k using Fin.cases <;> exact contDiffAt_const (c := (0 : ℝ))
  have hk : ContDiffAt ℝ 1 (kinetic b) z :=
    (ContDiffAt.sum (s := univ) fun i _ => (hv i).pow 2).div_const _
  refine ⟨hm,hq,fun k => ?_,hu⟩
  exact ((hu k).add ((hm k).mul ((contDiffAt_const (c := (0 : ℝ))).sub hk))).add
    (ContDiffAt.sum (s := univ) fun i _ => (hq i k).mul (hv i))

theorem regular (ht : t < z 0) (hc : 0 < C a u (xi x t z)) :
    Regular (body a u w x t) z := by
  obtain ⟨hm,hq,he,hu⟩ := smooth a u w x t ht hc
  exact ⟨potential_zero,
    fun i => (v_smooth a u w x t ht hc i).differentiableAt le_rfl,
    fun i j => (F_smooth a u w x t ht hc i j).differentiableAt le_rfl,
    fun k => (hm k).differentiableAt le_rfl,fun i k => (hq i k).differentiableAt le_rfl,
    fun k => (hu k).differentiableAt le_rfl,fun k => (he k).differentiableAt le_rfl⟩

theorem gradient (ht : t < z 0) (i j : Axis) :
    grad (body a u w x t) z i j =
      if i = 0 ∧ j = 0 then slope a / (z 0 - t) else 0 := by
  fin_cases i
  · change dx j.succ (fun y => v a u (xi x t y)) z = _
    rw [profile_dx x t ht (v_deriv a u _)]
    fin_cases j <;> simp +decide [basis,Pi.single_apply,div_eq_mul_inv]
  · simp +decide [grad,body,axial,dx]
  · simp +decide [grad,body,axial,dx]

theorem curl (ht : t < z 0) (i j : Axis) :
    grad (body a u w x t) z i j - grad (body a u w x t) z j i = 0 := by
  simp only [gradient a u w x t ht,and_comm (a := i = 0) (b := j = 0),sub_self]

theorem dilation (ht : t < z 0) :
    trace (grad (body a u w x t) z) = slope a / (z 0 - t) := by
  simp +decide [trace,Fin.sum_univ_three,gradient a u w x t ht]

theorem work (ht : t < z 0) :
    reversible (body a u w x t) z =
      -(body a u w x t).p z * (slope a / (z 0 - t)) := by
  rw [reversible,dilation a u w x t ht]

theorem contraction (ht : t < z 0) {f : ℝ → ℝ} {f' : ℝ}
    (h : HasDerivAt f f' (xi x t z)) :
    (∑ k, mass (body a u w x t) k z * dx k (fun y => f (xi x t y)) z) =
      rho a u (xi x t z) * C a u (xi x t z) * f' / (z 0 - t) := by
  rw [Fin.sum_univ_four]
  have hn : mass (body a u w x t) 1 z = rho a u (xi x t z) * v a u (xi x t z) := rfl
  simp only [profile_dx x t ht h,hn]
  simp +decide [basis,Pi.single_apply,mass,body,axial,v]
  ring

theorem kinematics (ht : t < z 0) (hc : 0 < C a u (xi x t z)) (i j : Axis) :
    advect (body a u w x t) z i j =
      (body a u w x t).ρ z * stretch (grad (body a u w x t) z) ((body a u w x t).F z) i j := by
  have hs : stretch (grad (body a u w x t) z) ((body a u w x t).F z) i j =
      if i = 0 ∧ j = 0 then slope a / (z 0 - t) * scale a u (xi x t z) else 0 := by
    simp only [stretch,Fin.sum_univ_three,gradient a u w x t ht]
    by_cases hi : i = 0
    · fin_cases j <;> simp +decide [body,eye,hi]
    · simp [hi]
  rw [hs,advect]
  by_cases h : i = 0 ∧ j = 0
  · have hd (k : Slot) : dF (body a u w x t) k z i j =
        dx k (fun y => scale a u (xi x t y)) z := by
      simp only [dF,body,if_pos h]
    simp only [hd,if_pos h,contraction a u w x t ht (scale_deriv a u hc)]
    change _ = rho a u (xi x t z) * _
    rw [←mul_assoc, mul_assoc (rho a u (xi x t z)) (C a u (xi x t z)),
      mul_div_cancel₀ _ hc.ne']
    ring
  · simp [dF,body,h,dx]

theorem continuity (ht : t < z 0) (hc : 0 < C a u (xi x t z)) :
    divergence (mass (body a u w x t)) z = 0 := by
  have hr := rho_deriv a u hc
  have hv := v_deriv a u (xi x t z)
  rw [divergence,Fin.sum_univ_four]
  change dx 0 (fun y => rho a u (xi x t y) * 1) z +
    dx 1 (fun y => rho a u (xi x t y) * v a u (xi x t y)) z +
    dx 2 (fun y => rho a u (xi x t y) * 0) z +
    dx 3 (fun y => rho a u (xi x t y) * w) z = 0
  rw [profile_dx x t ht (hr.mul_const 1),profile_dx x t ht (hr.mul hv),
    profile_dx x t ht (hr.mul_const 0),profile_dx x t ht (hr.mul_const w)]
  simp +decide [basis,Pi.single_apply,v]
  have h := sub_pos.mpr ht
  field_simp
  ring

end Kasumi.Impact.Fan
#print axioms Kasumi.Impact.Fan.stress_eq
#print axioms Kasumi.Impact.Fan.viscosity_zero
#print axioms Kasumi.Impact.Fan.temperature
#print axioms Kasumi.Impact.Fan.gas
#print axioms Kasumi.Impact.Fan.entropy
#print axioms Kasumi.Impact.Fan.jac_eq
#print axioms Kasumi.Impact.Fan.volume
#print axioms Kasumi.Impact.Fan.xi_smooth
#print axioms Kasumi.Impact.Fan.xi_dx
#print axioms Kasumi.Impact.Fan.profile_dx
#print axioms Kasumi.Impact.Fan.v_smooth
#print axioms Kasumi.Impact.Fan.F_smooth
#print axioms Kasumi.Impact.Fan.traction_eq
#print axioms Kasumi.Impact.Fan.smooth
#print axioms Kasumi.Impact.Fan.regular
#print axioms Kasumi.Impact.Fan.gradient
#print axioms Kasumi.Impact.Fan.curl
#print axioms Kasumi.Impact.Fan.dilation
#print axioms Kasumi.Impact.Fan.work
#print axioms Kasumi.Impact.Fan.contraction
#print axioms Kasumi.Impact.Fan.kinematics
#print axioms Kasumi.Impact.Fan.continuity
