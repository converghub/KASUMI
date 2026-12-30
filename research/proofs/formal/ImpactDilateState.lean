import ImpactRelease

/-! On the expanding branch the gradient has one positive longitudinal
entry and one transverse shear entry. The latter leaves the determinant
and the divergence unchanged. All currents are locally C¹ away from
the apex and vacuum. -/
noncomputable section
namespace Kasumi.Impact.Film.Release
open Coupled Finset

variable (d : Setup) (a : Fluid) (u x t : ℝ) (b i : Bool) {z : X}

theorem traction_eq (j : Axis) :
    traction (branch d a u x t b i) j = traction (Fan.body a u 0 x t) j := by
  funext k r
  cases k using Fin.cases with
  | zero => rfl
  | succ l =>
    change stress (branch d a u x t b i) r j l = stress (Fan.body a u 0 x t) r j l
    rw [pressure,Fan.stress_eq]
    rfl

theorem gradient (ht : t < z 0) (j l : Axis) :
    grad (branch d a u x t b i) z j l =
      grad (Fan.body a u 0 x t) z j l + shearEntry d j l := by
  fin_cases j
  · simp +decide [shearEntry]
    rfl
  · simp +decide [shearEntry]
    rfl
  · change dx l.succ (lateral d b i) z = _
    rw [lateral_dx,Fan.gradient a u 0 x t ht]
    fin_cases l <;> simp +decide [basis,Pi.single_apply,shearEntry]

theorem dilation (ht : t < z 0) :
    trace (grad (branch d a u x t b i) z) = Fan.slope a / (z 0 - t) := by
  simp +decide [trace,Fin.sum_univ_three,gradient d a u x t b i ht,
    Fan.gradient a u 0 x t ht,shearEntry]

theorem dilating (ht : t < z 0) (_hc : 0 < Fan.C a u (Fan.xi x t z)) :
    (branch d a u x t b i).μ z = viscosityLaw d (branch d a u x t b i) z := by
  rw [viscosityLaw,dilation d a u x t b i ht,
    if_pos (div_pos (Fan.slope_pos a) (sub_pos.mpr ht))]
  rfl

theorem volume (hc : 0 < Fan.C a u (Fan.xi x t z)) :
    0 < jac ((branch d a u x t b i).F z) ∧
    (branch d a u x t b i).ρ z * jac ((branch d a u x t b i).F z) = a.ρ := by
  have h : jac ((branch d a u x t b i).F z) = jac ((Fan.body a u 0 x t).F z) := by
    simp +decide [jac,Matrix.det_fin_three,branch,Fan.body,eye,shearEntry]
  rw [h]
  exact Fan.volume a u 0 x t hc

theorem velocity_smooth (ht : t < z 0) (hc : 0 < Fan.C a u (Fan.xi x t z)) (j : Axis) :
    ContDiffAt ℝ 1 (fun r => (branch d a u x t b i).v r j) z := by
  fin_cases j
  · exact Fan.v_smooth a u 0 x t ht hc 0
  · exact contDiffAt_const (c := (0 : ℝ))
  · exact (lateral_smooth d b i).contDiffAt

theorem flux_smooth (ht : t < z 0) (hc : 0 < Fan.C a u (Fan.xi x t z)) :
    ContDiffAt ℝ 1 (fun r => (branch d a u x t b i).q r 1) z :=
  ((Fan.profile_smooth a u hc).2.1.comp z (Fan.xi_smooth x t ht)).mul
    (((drift_smooth d).pow 2).mul (y_smooth b)).contDiffAt

theorem traction_smooth (ht : t < z 0) (hc : 0 < Fan.C a u (Fan.xi x t z))
    (j : Axis) (k : Slot) :
    ContDiffAt ℝ 1 (traction (branch d a u x t b i) j k) z := by
  rw [traction_eq]
  cases k using Fin.cases with
  | zero => exact contDiffAt_const (c := (0 : ℝ))
  | succ l =>
    rw [Fan.traction_eq]
    split
    · exact (((Fan.profile_smooth a u hc).2.2.1.comp z
        (Fan.xi_smooth x t ht)).sub contDiffAt_const).neg
    · exact contDiffAt_const

theorem smooth (ht : t < z 0) (hc : 0 < Fan.C a u (Fan.xi x t z))
    (j : Channel) (k : Slot) :
    ContDiffAt ℝ 1 (j.flow (branch d a u x t b i) k) z := by
  let B := branch d a u x t b i
  have hv := velocity_smooth d a u x t b i ht hc
  have hξ := Fan.xi_smooth x t ht
  obtain ⟨_,hr,_,he,_⟩ := Fan.profile_smooth a u hc
  have hρ : ContDiffAt ℝ 1 B.ρ z := hr.comp z hξ
  have hm : ContDiffAt ℝ 1 (mass B k) z := by
    cases k using Fin.cases with
    | zero => exact hρ.mul (contDiffAt_const (c := (1 : ℝ)))
    | succ l => exact hρ.mul (hv l)
  have hp (l : Axis) : ContDiffAt ℝ 1 (momentum B l k) z :=
    (hm.mul (hv l)).sub (traction_smooth d a u x t b i ht hc l k)
  have hu : ContDiffAt ℝ 1 (thermal B k) z := by
    refine (hm.mul (he.comp z hξ)).add ?_
    fin_cases k
    · exact contDiffAt_const (c := (0 : ℝ))
    · exact contDiffAt_const (c := (0 : ℝ))
    · exact flux_smooth d a u x t b i ht hc
    · exact contDiffAt_const (c := (0 : ℝ))
  have hk : ContDiffAt ℝ 1 (kinetic B) z :=
    (ContDiffAt.sum (s := univ) fun l _ => (hv l).pow 2).div_const _
  cases j with
  | density => exact hm
  | impulse l => exact hp l
  | caloric => exact hu
  | energy =>
    exact (hu.add (hm.mul ((contDiffAt_const (c := (0 : ℝ))).sub hk))).add
      (ContDiffAt.sum (s := univ) fun l _ => (hp l).mul (hv l))

theorem branch_regular (ht : t < z 0) (hc : 0 < Fan.C a u (Fan.xi x t z)) :
    Regular (branch d a u x t b i) z := by
  have h := smooth d a u x t b i ht hc
  refine ⟨potential_zero,fun j => (velocity_smooth d a u x t b i ht hc j).differentiableAt le_rfl,
    ?_,fun k => (h .density k).differentiableAt le_rfl,
    fun j k => (h (.impulse j) k).differentiableAt le_rfl,
    fun k => (h .caloric k).differentiableAt le_rfl,
    fun k => (h .energy k).differentiableAt le_rfl⟩
  intro j l
  exact ((Fan.F_smooth a u 0 x t ht hc j l).add
    (((contDiff_apply ℝ ℝ (0 : Slot)).contDiffAt.sub contDiffAt_const).mul
      contDiffAt_const)).differentiableAt le_rfl

end Kasumi.Impact.Film.Release
#print axioms Kasumi.Impact.Film.Release.traction_eq
#print axioms Kasumi.Impact.Film.Release.gradient
#print axioms Kasumi.Impact.Film.Release.dilation
#print axioms Kasumi.Impact.Film.Release.dilating
#print axioms Kasumi.Impact.Film.Release.volume
#print axioms Kasumi.Impact.Film.Release.velocity_smooth
#print axioms Kasumi.Impact.Film.Release.flux_smooth
#print axioms Kasumi.Impact.Film.Release.traction_smooth
#print axioms Kasumi.Impact.Film.Release.smooth
#print axioms Kasumi.Impact.Film.Release.branch_regular
