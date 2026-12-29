import ImpactFan
import ImpactPulseMach

/-! A material coordinate for the expanding fluid, normalized to unit
spatial derivative in the incident state. Both end values are evaluated at
the original space-time event, without resetting the transverse profile. -/
noncomputable section
namespace Kasumi.Impact.Fan.Shear
open Coupled

variable (a : Fluid) (u : ℝ) (f : ℝ → ℝ) (x t : ℝ) {z : X}

def label (y : X) := -(y 0 - t) * rho a u (xi x t y) * C a u (xi x t y) / a.ρ

def body : Body :=
  { Fan.body a u 0 x t with
    v := fun y => axial (v a u (xi x t y)) (f (label a u x t y))
    F := fun y i j => if i = 2 ∧ j = 0 then y 0 * deriv f (label a u x t y)
      else (Fan.body a u 0 x t).F y i j }

theorem frozen (z : X) :
    Fan.Match (body a u f x t) (Fan.body a u (f (label a u x t z)) x t) z := by
  have hs : stress (body a u f x t) z = stress (Fan.body a u (f (label a u x t z)) x t) z := by
    funext i j
    simp [stress,body,Fan.body,elastic]
  exact ⟨by rw [Seam.state,Seam.state,hs]; rfl,rfl,rfl,rfl⟩

theorem stress_eq (z : X) :
    stress (body a u f x t) z = stress (Fan.body a u 0 x t) z := by
  funext i j
  simp [stress,body,Fan.body,elastic]

theorem traction_eq (i : Axis) :
    traction (body a u f x t) i = traction (Fan.body a u 0 x t) i := by
  funext k y
  simp only [traction,stress_eq]

theorem label_profile {s : ℝ} (hc : 0 < C a u s) :
    HasDerivAt (fun r => -(rho a u r * C a u r) / a.ρ) (rho a u s / a.ρ) s := by
  apply (((rho_deriv a u hc).mul (C_deriv a u s)).neg.div_const a.ρ).congr_deriv
  rw [div_mul_cancel₀ _ hc.ne',←slope_eq]
  ring

theorem label_smooth (ht : t < z 0) (hc : 0 < C a u (xi x t z)) :
    ContDiffAt ℝ 1 (label a u x t) z := by
  have hxi := xi_smooth x t ht
  have hC : ContDiffAt ℝ 1 (C a u) (xi x t z) :=
    contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const))
  have h₀ : ContDiffAt ℝ 1 (fun y : X => -(y 0 - t)) z :=
    ((contDiff_apply ℝ ℝ (0 : Slot)).contDiffAt.sub contDiffAt_const).neg
  exact ((h₀.mul ((profile_smooth a u hc).2.1.comp z hxi)).mul (hC.comp z hxi)).div_const _

theorem label_dx (ht : t < z 0) (hc : 0 < C a u (xi x t z)) (k : Slot) :
    dx k (label a u x t) z = rho a u (xi x t z) / a.ρ *
      (basis k 1 - v a u (xi x t z) * basis k 0) := by
  have he : label a u x t = fun y =>
      (y 0 - t) * (-(rho a u (xi x t y) * C a u (xi x t y)) / a.ρ) := by
    funext y
    unfold label
    ring
  have h₀ := (differentiableAt_apply (𝕜 := ℝ) (0 : Slot) z).sub_const t
  have hd : dx k (fun y => y 0 - t) z = basis k 0 := by
    have coord : HasDerivAt (fun r => ray k z r 0) (basis k 0) 0 := by
      simpa [ray] using ((hasDerivAt_id' (0 : ℝ)).mul_const (basis k 0)).const_add (z 0)
    exact (along h₀ k).unique (coord.sub_const t)
  have h := label_profile a u hc
  have hp : DifferentiableAt ℝ (fun y => -(rho a u (xi x t y) * C a u (xi x t y)) / a.ρ) z :=
    h.differentiableAt.comp z ((xi_smooth x t ht).differentiableAt le_rfl)
  rw [he,Chart.product h₀ hp k,hd]
  rw [profile_dx x t ht h]
  rw [mul_left_comm,mul_div_cancel₀ _ (sub_pos.mpr ht).ne',v]
  ring

theorem label_space (ht : t < z 0) (hc : 0 < C a u (xi x t z)) :
    dx 1 (label a u x t) z = rho a u (xi x t z) / a.ρ := by
  simp +decide [label_dx a u x t ht hc,basis,Pi.single_apply]

theorem label_time (ht : t < z 0) (hc : 0 < C a u (xi x t z)) :
    dx 0 (label a u x t) z = -v a u (xi x t z) * rho a u (xi x t z) / a.ρ := by
  simp +decide [label_dx a u x t ht hc,basis,Pi.single_apply]
  ring

theorem carried_dx (ht : t < z 0) (hc : 0 < C a u (xi x t z))
    (hf : DifferentiableAt ℝ f (label a u x t z)) (k : Slot) :
    dx k (fun y => f (label a u x t y)) z =
      deriv f (label a u x t z) * dx k (label a u x t) z := by
  have h := (label_smooth a u x t ht hc).differentiableAt le_rfl
  exact (along (hf.comp z h) k).unique
    (hf.hasDerivAt.comp_of_eq 0 (along h k) (by rw [ray_zero]))

theorem head_label (ht : t < z 0) (hz : xi x t z = head a u) :
    label a u x t z = z 1 - x - u * (z 0 - t) := by
  obtain ⟨hC,_,hr,_⟩ := head_values a u
  have h := (div_eq_iff (sub_pos.mpr ht).ne').mp hz
  rw [label,hz,hr,hC,h,head]
  have hd := a.density
  field_simp
  ring

theorem tail_label {d : ℝ} (hd : -a.P < d) (ht : t < z 0) (hz : xi x t z = tail a u d) :
    label a u x t z = (rhoStar a d / a.ρ) * (z 1 - x - uStar a u d * (z 0 - t)) := by
  have h := (div_eq_iff (sub_pos.mpr ht).ne').mp hz
  rw [label,hz,(tail_values a u hd).2.1,C_tail,h,tail]
  ring

end Kasumi.Impact.Fan.Shear
#print axioms Kasumi.Impact.Fan.Shear.frozen
#print axioms Kasumi.Impact.Fan.Shear.stress_eq
#print axioms Kasumi.Impact.Fan.Shear.traction_eq
#print axioms Kasumi.Impact.Fan.Shear.label_profile
#print axioms Kasumi.Impact.Fan.Shear.label_smooth
#print axioms Kasumi.Impact.Fan.Shear.label_dx
#print axioms Kasumi.Impact.Fan.Shear.label_space
#print axioms Kasumi.Impact.Fan.Shear.label_time
#print axioms Kasumi.Impact.Fan.Shear.carried_dx
#print axioms Kasumi.Impact.Fan.Shear.head_label
#print axioms Kasumi.Impact.Fan.Shear.tail_label
