import ImpactDilateMotion

/-! Conservative thermal and total energy budgets. The longitudinal
pressure work survives the release. The transverse heat flux exports
precisely the local heating by drag in each phase. -/
noncomputable section
namespace Kasumi.Impact.Film.Release
open Coupled Finset

variable (d : Setup) (a : Fluid) (u x t : ℝ) (b i : Bool) {z : X}

theorem drag_heat (z : X) :
    PhaseDrag.heat (velocities (system d a u x t b) z) ((system d a u x t b).resistance z) i =
      Fan.rho a u (Fan.xi x t z) * drift d (z 0)^2 := by
  cases i <;> simp [PhaseDrag.heat,PhaseDrag.dist2,Fintype.sum_bool,Fin.sum_univ_three,
    velocities,system,branch,axial,lateral,sign] <;> ring

theorem drag_positive (hc : 0 < Fan.C a u (Fan.xi x t z)) :
    0 < PhaseDrag.heat (velocities (system d a u x t b) z)
      ((system d a u x t b).resistance z) i := by
  rw [drag_heat]
  exact mul_pos (Fan.rho_pos a u hc) (sq_pos_of_pos (drift_pos d (z 0)))

theorem cross_rate (ht : t < z 0) (hc : 0 < Fan.C a u (Fan.xi x t z))
    {s g : Scalar} (hs : DifferentiableAt ℝ s z) (hg : DifferentiableAt ℝ g z) :
    divergence (crossCurrent (branch d a u x t b i) s g) z =
      (∑ k, mass (branch d a u x t b i) k z * dx k s z) + dx 2 g z := by
  let B := branch d a u x t b i
  have h := branch_regular d a u x t b i ht hc
  have e (k : Slot) : dx k (crossCurrent B s g k) z =
      dx k (fun r => mass B k r * s r) z + if k = 2 then dx 2 g z else 0 := by
    unfold crossCurrent
    by_cases hk : k = 2
    · subst k
      simp only [if_true,dx,B]
      rw [fderiv_add ((h.m 2).mul hs) hg,ContinuousLinearMap.add_apply]
    · simp only [hk,if_false,add_zero]
  rw [← advected d a u x t b i ht hc hs]
  change divergence (crossCurrent B s g) z = _
  simp only [divergence,e,sum_add_distrib,sum_ite_eq',mem_univ,if_true,B]

theorem flux_dx (ht : t < z 0) (hc : 0 < Fan.C a u (Fan.xi x t z)) :
    dx 2 (fun r => (branch d a u x t b i).q r 1) z =
      Fan.rho a u (Fan.xi x t z) * drift d (z 0)^2 := by
  have h := along ((flux_smooth d a u x t b i ht hc).differentiableAt le_rfl) 2
  have g := (((film_coord z 2 2).add_const (if b then 0 else (-1 : ℝ))).const_mul
    (drift d (z 0)^2)).const_mul (Fan.rho a u (Fan.xi x t z))
  apply h.unique
  simpa +decide [branch,Fan.xi,y,ray,basis,Pi.single_apply] using g

theorem thermal_rate (ht : t < z 0) (hc : 0 < Fan.C a u (Fan.xi x t z)) :
    divergence (thermal (branch d a u x t b i)) z = reversible (branch d a u x t b i) z +
      Fan.rho a u (Fan.xi x t z) * drift d (z 0)^2 := by
  let B := branch d a u x t b i
  have hq : thermal B = crossCurrent B (fun r => Fan.e a u (Fan.xi x t r))
      (fun r => B.q r 1) := by
    funext k r
    fin_cases k <;> rfl
  have he : DifferentiableAt ℝ (fun r => Fan.e a u (Fan.xi x t r)) z :=
    (Fan.e_deriv a u hc).differentiableAt.comp z ((Fan.xi_smooth x t ht).differentiableAt le_rfl)
  change divergence (thermal B) z = _
  rw [hq,cross_rate d a u x t b i ht hc he
    ((flux_smooth d a u x t b i ht hc).differentiableAt le_rfl),
    flux_dx d a u x t b i ht hc,contraction d a u x t b i ht (Fan.e_deriv a u hc),
    reversible,dilation d a u x t b i ht,mul_div_cancel₀ _ (mul_pos (Fan.rho_pos a u hc) hc).ne',
    mul_div_assoc]
  rfl

theorem drag_power (z : X) :
    energySource (system d a u x t b) z i +
      (∑ j, resistance (system d a u x t b) z i j * (branch d a u x t b i).v z j) =
      Fan.rho a u (Fan.xi x t z) * drift d (z 0)^2 := by
  rw [← drag_heat d a u x t b i z,PhaseDrag.local_power]
  have e : PhaseDrag.lap ((system d a u x t b).exchange z)
      (fun j => ((system d a u x t b).phase j).θ z) i = 0 := by
    simp [system,PhaseDrag.lap]
  rw [energySource,e,sub_zero,PhaseAffine.dot]
  simp only [mul_comm (resistance _ _ _ _)]
  change -_ / 2 + (∑ j, velocities (system d a u x t b) z i j *
    resistance (system d a u x t b) z i j) = _
  unfold resistance
  ring

theorem energy (ht : t < z 0) (hc : 0 < Fan.C a u (Fan.xi x t z)) :
    divergence (total (branch d a u x t b i)) z = energySource (system d a u x t b) z i := by
  have h := residual (branch_regular d a u x t b i ht hc) (resistance (system d a u x t b) z i)
    (energySource (system d a u x t b) z i)
  simp only [thermal_rate d a u x t b i ht hc,viscous,defect,continuity d a u x t b i ht hc,
    impulse d a u x t b i ht hc,kinematics d a u x t b i ht hc,neg_add_cancel,sub_self,
    contract,mul_zero,zero_mul,sum_const_zero] at h
  linarith only [h,drag_power d a u x t b i z]

theorem flow (ht : t < z 0) (hc : 0 < Fan.C a u (Fan.xi x t z)) :
    Coupled.System (system d a u x t b) z := by
  have hr := Fan.rho_pos a u hc
  refine ⟨⟨?_,?_⟩,⟨fun _ _ => rfl,fun _ _ => le_rfl⟩,fun r =>
    ⟨branch_regular d a u x t b r ht hc,hr,le_rfl,le_rfl,
      continuity d a u x t b r ht hc,impulse d a u x t b r ht hc,
      energy d a u x t b r ht hc,kinematics d a u x t b r ht hc⟩⟩
  · intro r j
    simp only [system,eq_comm (a := r) (b := j)]
  · intro r j
    exact ite_nonneg le_rfl (half_pos hr).le

end Kasumi.Impact.Film.Release
#print axioms Kasumi.Impact.Film.Release.drag_heat
#print axioms Kasumi.Impact.Film.Release.drag_positive
#print axioms Kasumi.Impact.Film.Release.cross_rate
#print axioms Kasumi.Impact.Film.Release.flux_dx
#print axioms Kasumi.Impact.Film.Release.thermal_rate
#print axioms Kasumi.Impact.Film.Release.drag_power
#print axioms Kasumi.Impact.Film.Release.energy
#print axioms Kasumi.Impact.Film.Release.flow
