import ImpactDilateState

/-! The lateral velocity depends on time and the transverse strip coordinate.
Only the third velocity component carries it. Its acceleration accounts
for the resistance force, while the deformation accumulates the shear. -/
noncomputable section
namespace Kasumi.Impact.Film.Release
open Coupled Finset

variable (d : Setup) (a : Fluid) (u x t : ℝ) (b i : Bool) {z : X}

theorem force (z : X) (j : Axis) :
    resistance (system d a u x t b) z i j =
      if j = 2 then Fan.rho a u (Fan.xi x t z) * sign i * drift d (z 0) else 0 := by
  fin_cases j <;> cases i <;>
    simp +decide [resistance,PhaseDrag.force,PhaseDrag.lap,Fintype.sum_bool,velocities,
      system,branch,axial,lateral,sign] <;> ring

theorem mass_eq (z : X) (k : Slot) :
    mass (branch d a u x t b i) k z = mass (Fan.body a u (lateral d b i z) x t) k z := rfl

theorem transverse_mass (z : X) : mass (branch d a u x t b i) 2 z = 0 :=
  mul_zero (Fan.rho a u (Fan.xi x t z))

theorem continuity (ht : t < z 0) (hc : 0 < Fan.C a u (Fan.xi x t z)) :
    divergence (mass (branch d a u x t b i)) z = 0 := by
  have h₃ : dx 3 (mass (branch d a u x t b i) 3) z = 0 := by
    have h := along ((branch_regular d a u x t b i ht hc).m 3) 3
    have he (s : ℝ) : mass (branch d a u x t b i) 3 (ray 3 z s) =
        mass (branch d a u x t b i) 3 z := by
      change Fan.rho a u (Fan.xi x t (ray 3 z s)) * lateral d b i (ray 3 z s) =
        Fan.rho a u (Fan.xi x t z) * lateral d b i z
      simp +decide [Fan.xi,lateral,y,ray,basis,Pi.single_apply]
    simp_rw [he] at h
    exact h.unique (hasDerivAt_const _ _)
  have h₀ : dx 3 (mass (Fan.body a u 0 x t) 3) z = 0 := by
    change dx 3 (fun r => Fan.rho a u (Fan.xi x t r) * 0) z = 0
    simp [dx]
  have h := Fan.continuity a u 0 x t ht hc
  rw [divergence,Fin.sum_univ_four,h₀] at h
  rw [divergence,Fin.sum_univ_four,h₃]
  exact h

theorem stretch_eq (ht : t < z 0) (w : ℝ) (j l : Axis) :
    stretch (grad (branch d a u x t b i) z) ((branch d a u x t b i).F z) j l =
      stretch (grad (Fan.body a u w x t) z) ((Fan.body a u w x t).F z) j l +
        shearEntry d j l := by
  simp only [stretch,Fin.sum_univ_three,gradient d a u x t b i ht,
    Fan.gradient a u 0 x t ht,Fan.gradient a u w x t ht]
  fin_cases j <;> fin_cases l <;> simp +decide [branch,Fan.body,shearEntry,eye]

theorem deform_rate (ht : t < z 0) (hc : 0 < Fan.C a u (Fan.xi x t z))
    (w : ℝ) (j l : Axis) (k : Slot) :
    dF (branch d a u x t b i) k z j l =
      dF (Fan.body a u w x t) k z j l + basis k 0 * shearEntry d j l := by
  apply (along ((branch_regular d a u x t b i ht hc).deform j l) k).unique
  exact (along ((Fan.regular a u w x t ht hc).deform j l) k).add
    (((film_coord z k 0).sub_const d.start).mul_const (shearEntry d j l))

theorem kinematics (ht : t < z 0) (hc : 0 < Fan.C a u (Fan.xi x t z)) (j l : Axis) :
    advect (branch d a u x t b i) z j l = (branch d a u x t b i).ρ z *
      stretch (grad (branch d a u x t b i) z) ((branch d a u x t b i).F z) j l := by
  let w := lateral d b i z
  let B := Fan.body a u w x t
  rw [stretch_eq d a u x t b i ht w,mul_add,advect]
  simp only [deform_rate d a u x t b i ht hc w,mass_eq,mul_add,sum_add_distrib]
  change advect B z j l + (∑ k, mass B k z * (basis k 0 * shearEntry d j l)) = _
  rw [Fan.kinematics a u w x t ht hc]
  congr 1
  rw [Fin.sum_univ_four]
  simp +decide [basis,Pi.single_apply,mass,B,branch,Fan.body]

theorem advected (ht : t < z 0) (hc : 0 < Fan.C a u (Fan.xi x t z))
    {g : Scalar} (hg : DifferentiableAt ℝ g z) :
    divergence (fun k r => mass (branch d a u x t b i) k r * g r) z =
      ∑ k, mass (branch d a u x t b i) k z * dx k g z := by
  have h := branch_regular d a u x t b i ht hc
  rw [divergence]
  simp only [fun k => Chart.product (h.m k) hg k,sum_add_distrib,←mul_sum]
  change _ + g z * divergence (mass (branch d a u x t b i)) z = _
  rw [continuity d a u x t b i ht hc,mul_zero,add_zero]

theorem contraction (ht : t < z 0) {g : ℝ → ℝ} {g' : ℝ}
    (hg : HasDerivAt g g' (Fan.xi x t z)) :
    (∑ k, mass (branch d a u x t b i) k z * dx k (fun r => g (Fan.xi x t r)) z) =
      Fan.rho a u (Fan.xi x t z) * Fan.C a u (Fan.xi x t z) * g' / (z 0 - t) :=
  Fan.contraction a u (lateral d b i z) x t ht hg

theorem acceleration (ht : t < z 0) (hc : 0 < Fan.C a u (Fan.xi x t z)) (j : Axis) :
    (∑ k, mass (branch d a u x t b i) k z * dx k (fun r => (branch d a u x t b i).v r j) z) =
      divergence (traction (branch d a u x t b i) j) z - resistance (system d a u x t b) z i j := by
  rw [traction_eq,Fan.traction_div a u 0 x t ht hc,force]
  fin_cases j
  · simp +decide only [Fin.zero_eta,if_true,if_false,sub_zero]
    exact contraction d a u x t b i ht (Fan.v_deriv a u _)
  · simp +decide [dx,branch,axial]
  · change (∑ k, mass (branch d a u x t b i) k z * dx k (lateral d b i) z) = _
    rw [Fin.sum_univ_four,transverse_mass]
    simp +decide [lateral_dx,basis,Pi.single_apply,mass,branch,Fan.body]
    ring

theorem impulse (ht : t < z 0) (hc : 0 < Fan.C a u (Fan.xi x t z)) (j : Axis) :
    divergence (momentum (branch d a u x t b i) j) z = -resistance (system d a u x t b) z i j := by
  let B := branch d a u x t b i
  have h := branch_regular d a u x t b i ht hc
  have hd (k : Slot) : dx k (momentum B j k) z =
      dx k (fun r => mass B k r * B.v r j) z - dx k (traction B j k) z :=
    (along (h.p j k) k).unique ((along ((h.m k).mul (h.velocity j)) k).sub
      (along ((traction_smooth d a u x t b i ht hc j k).differentiableAt le_rfl) k))
  change divergence (momentum B j) z = _
  simp only [divergence,hd,sum_sub_distrib]
  change divergence (fun k r => mass B k r * B.v r j) z - divergence (traction B j) z = _
  rw [advected d a u x t b i ht hc (h.velocity j),acceleration d a u x t b i ht hc]
  ring

end Kasumi.Impact.Film.Release
#print axioms Kasumi.Impact.Film.Release.force
#print axioms Kasumi.Impact.Film.Release.mass_eq
#print axioms Kasumi.Impact.Film.Release.transverse_mass
#print axioms Kasumi.Impact.Film.Release.continuity
#print axioms Kasumi.Impact.Film.Release.stretch_eq
#print axioms Kasumi.Impact.Film.Release.deform_rate
#print axioms Kasumi.Impact.Film.Release.kinematics
#print axioms Kasumi.Impact.Film.Release.advected
#print axioms Kasumi.Impact.Film.Release.contraction
#print axioms Kasumi.Impact.Film.Release.acceleration
#print axioms Kasumi.Impact.Film.Release.impulse
