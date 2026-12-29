import ImpactRailFront

/-! Compatibility of the longitudinal compression and the transverse
finite deformation. The transverse label is shared by the two traces. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine
open Film (sign film_coord)

variable (d : Drive) (a : Fluid) (u J : ℝ) (b i : Bool) (x : X)

variable {δ : ℝ}

theorem stretch_jump (hδ : 0 ≤ δ) :
    a.Z δ * ((a.r δ)⁻¹ - 1) = -(a.ρ * a.v δ) := by
  have h : a.s δ * (a.r δ)⁻¹ = a.s δ - a.v δ := by
    rw [←div_eq_mul_inv,eq_comm,eq_div_iff (a.r_pos hδ).ne',mul_comm,a.mass hδ]
  rw [←a.rho_s,mul_assoc,mul_sub (a.s δ),h]
  ring

theorem volume_jump (hδ : 0 ≤ δ) :
    a.Z δ * ((a.post δ hδ).ρ⁻¹ - a.ρ⁻¹) = -a.v δ := by
  have hr := a.density
  apply mul_left_cancel₀ hr.ne'
  rw [mul_left_comm,show (a.post δ hδ).ρ = a.ρ * a.r δ from rfl,
    mul_sub,mul_inv_rev,mul_left_comm a.ρ (a.r δ)⁻¹,mul_inv_cancel₀ hr.ne',mul_one,
    stretch_jump a hδ,mul_neg]

theorem reference_post (hδ : 0 ≤ δ) :
    Interface.reference (body d (a.post δ hδ) (u-a.v δ) (a.r δ)⁻¹ b i) x axis =
      Interface.reference (body d a u 1 b i) x axis := by
  funext l
  rw [reference,reference,show (a.post δ hδ).ρ = a.ρ * a.r δ from rfl,
    mul_assoc a.ρ,mul_inv_cancel₀ (a.r_pos hδ).ne']

theorem hadamard (hδ : 0 ≤ δ) (j l : Axis) :
    let A := body d a u 1 b i
    let B := body d (a.post δ hδ) (u-a.v δ) (a.r δ)⁻¹ b i
    Interface.rate A x axis (u-a.s δ) * Interface.increment A B x j l =
      (B.v x j - A.v x j) * Interface.reference A x axis l := by
  dsimp only
  rw [pre_flux,reference]
  fin_cases j <;> fin_cases l <;>
    simp [Interface.increment,body,axial,tilt,axis,stretch_jump a hδ]
  ring

theorem impulse_jump (hδ : 0 ≤ δ) (j : Axis) :
    let A := body d a u 1 b i
    let B := body d (a.post δ hδ) (u-a.v δ) (a.r δ)⁻¹ b i
    dot (B.P (B.F x) j - A.P (A.F x) j) (Interface.reference A x axis) -
      (B.p x - A.p x) * axis j = Interface.rate A x axis (u-a.s δ) * (B.v x j - A.v x j) := by
  dsimp only
  rw [pre_flux]
  simp only [dot,Fin.sum_univ_three,reference]
  simp only [body,reinforced_piola_tilt,Pi.sub_apply,piola_axial]
  fin_cases j <;> simp [axis,axial,Fluid.post,a.Zv hδ]

theorem incremental (c : Fluid) (w : ℝ) (hδ : 0 ≤ δ) :
    let A := body d a u 1 b i
    let B := body d (a.post δ hδ) (u-a.v δ) (a.r δ)⁻¹ b i
    a.Z δ * Interface.work A B (body d c w J b i) x = c.p * a.v δ := by
  dsimp only
  have hh : contract ((body d c w J b i).P ((body d c w J b i).F x))
      (Interface.increment (body d a u 1 b i)
        (body d (a.post δ hδ) (u-a.v δ) (a.r δ)⁻¹ b i) x) = 0 := by
    simp only [body,reinforced_piola_tilt,contract,Interface.increment,Fin.sum_univ_three,
      piola_axial]
    simp [tilt]
  rw [Interface.work,hh,zero_sub,mul_neg,mul_left_comm]
  change -(c.p * (a.Z δ * ((a.post δ hδ).ρ⁻¹ - a.ρ⁻¹))) = _
  rw [volume_jump a hδ,mul_neg,neg_neg]

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.stretch_jump
#print axioms Kasumi.Impact.Atlas.Rail.volume_jump
#print axioms Kasumi.Impact.Atlas.Rail.reference_post
#print axioms Kasumi.Impact.Atlas.Rail.hadamard
#print axioms Kasumi.Impact.Atlas.Rail.impulse_jump
#print axioms Kasumi.Impact.Atlas.Rail.incremental
