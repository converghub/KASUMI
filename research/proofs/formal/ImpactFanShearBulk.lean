import ImpactFanShearLabel

/-! Regular Eulerian fields, velocity gradient and the deformation
transported by the shear. The off-diagonal material entry accumulates the
profile derivative, while the spatial vorticity scales with density. -/
noncomputable section
namespace Kasumi.Impact.Fan.Shear
open Coupled Finset

variable (a : Fluid) (u : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
  (x t : ℝ) {z : X}

include hf

theorem v_smooth (ht : t < z 0) (hc : 0 < C a u (xi x t z)) (i : Axis) :
    ContDiffAt ℝ 1 (fun y => (body a u f x t).v y i) z := by
  fin_cases i
  · exact Fan.v_smooth a u 0 x t ht hc 0
  · exact contDiffAt_const (c := (0 : ℝ))
  · exact (hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt.comp z
      (label_smooth a u x t ht hc)

theorem F_smooth (ht : t < z 0) (hc : 0 < C a u (xi x t z)) (i j : Axis) :
    ContDiffAt ℝ 1 (fun y => (body a u f x t).F y i j) z := by
  by_cases h : i = 2 ∧ j = 0
  · have h' : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv (n := 1)).mp hf |>.2.2
    simp only [body,if_pos h]
    exact (contDiff_apply ℝ ℝ (0 : Slot)).contDiffAt.mul
      (h'.contDiffAt.comp z (label_smooth a u x t ht hc))
  · simp only [body,if_neg h]
    exact Fan.F_smooth a u 0 x t ht hc i j

theorem smooth (ht : t < z 0) (hc : 0 < C a u (xi x t z)) :
    (∀ k, ContDiffAt ℝ 1 (mass (body a u f x t) k) z) ∧
    (∀ i k, ContDiffAt ℝ 1 (momentum (body a u f x t) i k) z) ∧
    (∀ k, ContDiffAt ℝ 1 (total (body a u f x t) k) z) ∧
    (∀ k, ContDiffAt ℝ 1 (thermal (body a u f x t) k) z) := by
  let b := body a u f x t
  obtain ⟨_,hr,hP,he,_⟩ := profile_smooth a u hc
  have hxi := xi_smooth x t ht
  have hv := v_smooth a u f hf x t ht hc
  have hr' : ContDiffAt ℝ 1 b.ρ z := hr.comp z hxi
  have hm (k : Slot) : ContDiffAt ℝ 1 (mass b k) z := by
    cases k using Fin.cases with
    | zero => exact hr'.mul (contDiffAt_const (c := 1))
    | succ j => exact hr'.mul (hv j)
  have htr (i : Axis) (k : Slot) : ContDiffAt ℝ 1 (traction b i k) z := by
    rw [traction_eq]
    cases k using Fin.cases with
    | zero => exact contDiffAt_const (c := (0 : ℝ))
    | succ j =>
      rw [Fan.traction_eq]
      split
      · exact ((hP.comp z hxi).sub contDiffAt_const).neg
      · exact contDiffAt_const
  have hq (i : Axis) (k : Slot) : ContDiffAt ℝ 1 (momentum b i k) z :=
    ((hm k).mul (hv i)).sub (htr i k)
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
    Regular (body a u f x t) z := by
  obtain ⟨hm,hq,he,hu⟩ := smooth a u f hf x t ht hc
  exact ⟨potential_zero,
    fun i => (v_smooth a u f hf x t ht hc i).differentiableAt le_rfl,
    fun i j => (F_smooth a u f hf x t ht hc i j).differentiableAt le_rfl,
    fun k => (hm k).differentiableAt le_rfl,fun i k => (hq i k).differentiableAt le_rfl,
    fun k => (hu k).differentiableAt le_rfl,fun k => (he k).differentiableAt le_rfl⟩

theorem gradient (ht : t < z 0) (hc : 0 < C a u (xi x t z)) (i j : Axis) :
    grad (body a u f x t) z i j =
      if i = 2 ∧ j = 0 then deriv f (label a u x t z) * (rho a u (xi x t z) / a.ρ)
      else grad (Fan.body a u 0 x t) z i j := by
  by_cases hi : i = 2
  · subst i
    change dx j.succ (fun y => f (label a u x t y)) z = _
    rw [carried_dx a u f x t ht hc (hf.differentiable (by norm_num) _),
      label_dx a u x t ht hc,Fan.gradient a u 0 x t ht]
    fin_cases j <;> simp +decide [basis,Pi.single_apply]
  · rw [if_neg (fun h => hi h.1)]
    fin_cases i <;> first | rfl | exact (hi rfl).elim

theorem curl (ht : t < z 0) (hc : 0 < C a u (xi x t z)) :
    Pulse.curl₂ (body a u f x t) z =
      rho a u (xi x t z) / a.ρ * (-deriv f (label a u x t z)) := by
  simp +decide [Pulse.curl₂,gradient a u f hf x t ht hc,Fan.gradient a u 0 x t ht]
  ring

theorem dilation (ht : t < z 0) (hc : 0 < C a u (xi x t z)) :
    trace (grad (body a u f x t) z) = slope a / (z 0 - t) := by
  simp +decide [trace,Fin.sum_univ_three,gradient a u f hf x t ht hc,Fan.gradient a u 0 x t ht]

theorem work (ht : t < z 0) (hc : 0 < C a u (xi x t z)) :
    reversible (body a u f x t) z = -(body a u f x t).p z * (slope a / (z 0 - t)) := by
  rw [reversible,dilation a u f hf x t ht hc]

omit hf

theorem viscosity_zero (z : X) : viscosity (body a u f x t) z = 0 := by
  simp [viscosity,diss,body,Fan.body]

theorem volume (hc : 0 < C a u (xi x t z)) :
    0 < jac ((body a u f x t).F z) ∧ (body a u f x t).ρ z * jac ((body a u f x t).F z) = a.ρ := by
  have h : jac ((body a u f x t).F z) = jac ((Fan.body a u 0 x t).F z) := by
    simp +decide [jac,Matrix.det_fin_three,body,Fan.body,eye]
  rw [h]
  exact Fan.volume a u 0 x t hc

theorem contraction (ht : t < z 0) {g : ℝ → ℝ} {g' : ℝ}
    (hg : HasDerivAt g g' (xi x t z)) :
    (∑ k, mass (body a u f x t) k z * dx k (fun y => g (xi x t y)) z) =
      rho a u (xi x t z) * C a u (xi x t z) * g' / (z 0 - t) := by
  simp only [fun k => (currents (frozen a u f x t z) k).1]
  exact Fan.contraction a u _ x t ht hg

theorem carried (ht : t < z 0) (hc : 0 < C a u (xi x t z)) {g : ℝ → ℝ}
    (hg : DifferentiableAt ℝ g (label a u x t z)) :
    (∑ k, mass (body a u f x t) k z * dx k (fun y => g (label a u x t y)) z) = 0 := by
  have h₁ : mass (body a u f x t) 1 z = rho a u (xi x t z) * v a u (xi x t z) := rfl
  rw [Fin.sum_univ_four]
  simp only [carried_dx a u g x t ht hc hg,label_dx a u x t ht hc,h₁]
  simp +decide [basis,Pi.single_apply,mass,body,Fan.body]
  ring

end Kasumi.Impact.Fan.Shear
#print axioms Kasumi.Impact.Fan.Shear.v_smooth
#print axioms Kasumi.Impact.Fan.Shear.F_smooth
#print axioms Kasumi.Impact.Fan.Shear.smooth
#print axioms Kasumi.Impact.Fan.Shear.regular
#print axioms Kasumi.Impact.Fan.Shear.gradient
#print axioms Kasumi.Impact.Fan.Shear.curl
#print axioms Kasumi.Impact.Fan.Shear.dilation
#print axioms Kasumi.Impact.Fan.Shear.work
#print axioms Kasumi.Impact.Fan.Shear.viscosity_zero
#print axioms Kasumi.Impact.Fan.Shear.volume
#print axioms Kasumi.Impact.Fan.Shear.contraction
#print axioms Kasumi.Impact.Fan.Shear.carried
