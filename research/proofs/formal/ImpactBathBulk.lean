import ImpactBathState

/-! The only surviving derivatives in the momentum balance come from
the decay of the drift. In the thermal balance the transverse flux
exports both the viscous work and the work of interphase resistance. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled Finset

variable (d : Setup) (a : Fluid) (u : ℝ) (b i : Bool) (z : X)

theorem wet_drag :
    PhaseDrag.heat (velocities (bath d a u b) z) ((bath d a u b).resistance z) i =
      a.ρ * drift d (z 0)^2 := by
  cases i <;> simp [PhaseDrag.heat,PhaseDrag.dist2,Fintype.sum_bool,Fin.sum_univ_three,
    velocities,bath,wet,axial,lateral,sign] <;> ring

theorem wet_force (j : Axis) :
    resistance (bath d a u b) z i j =
      if j = 2 then a.ρ * sign i * drift d (z 0) else 0 := by
  fin_cases j <;> cases i <;>
    simp +decide [resistance,PhaseDrag.force,PhaseDrag.lap,Fintype.sum_bool,velocities,
      bath,wet,axial,lateral,sign] <;> ring

theorem wet_continuity : divergence (mass (wet d a u b i)) z = 0 := by
  rw [divergence,Fin.sum_univ_four]
  change dx 0 (fun _ => a.ρ * 1) z + dx 1 (fun _ => a.ρ * u) z +
    dx 2 (fun _ => a.ρ * 0) z + dx 3 (fun x => a.ρ * lateral d b i x) z = 0
  rw [Chart.product (differentiableAt_const _)
    ((lateral_smooth d b i).differentiable le_rfl z) 3,lateral_dx]
  simp +decide [dx,basis,Pi.single_apply]

theorem wet_convection (f : Scalar) (hf : DifferentiableAt ℝ f z) :
    divergence (fun k x => mass (wet d a u b i) k x * f x) z =
      a.ρ * Pulse.material u (lateral d b i) f z := by
  have h := wet_regular d a u b i z
  have e (k : Slot) := Chart.product (h.m k) hf k
  rw [divergence]
  simp only [e,sum_add_distrib,←mul_sum]
  rw [show (∑ k, dx k (mass (wet d a u b i) k) z) = 0 from wet_continuity d a u b i z,
    mul_zero,add_zero]
  exact Pulse.contraction a.g a.ρ a.P u (lateral d b i) f z

theorem wet_traction (j : Axis) (k : Slot) :
    traction (wet d a u b i) j k z = traction (wet d a u b i) j k 0 := by
  cases k using Fin.cases with
  | zero => rfl
  | succ l => simp only [traction,Fin.cases_succ,wet_stress]

theorem wet_impulse (j : Axis) :
    divergence (momentum (wet d a u b i) j) z = -resistance (bath d a u b) z i j := by
  let B := wet d a u b i
  have h := wet_regular d a u b i z
  have e (k : Slot) :
      dx k (momentum B j k) z = dx k (fun x => mass B k x * B.v x j) z := by
    have c : momentum B j k = fun x => mass B k x * B.v x j - traction B j k 0 :=
      funext fun x => by rw [momentum,wet_traction d a u b i x]
    rw [c,dx,fderiv_sub_const,dx]
  change divergence (momentum B j) z = _
  simp only [divergence,e]
  rw [← divergence,wet_convection d a u b i z _ (h.velocity j),wet_force]
  fin_cases j
  · simp [Pulse.material,B,wet,axial,dx]
  · simp [Pulse.material,B,wet,axial,dx]
  · change a.ρ * Pulse.material u (lateral d b i) (lateral d b i) z =
      -(if (2 : Axis) = 2 then a.ρ * sign i * drift d (z 0) else 0)
    simp +decide [Pulse.material,lateral_dx,basis,Pi.single_apply]
    ring

theorem wet_dF (j l : Axis) (k : Slot) :
    dF (wet d a u b i) k z j l = basis k 0 * shearEntry d j l := by
  apply (along ((wet_regular d a u b i z).deform j l) k).unique
  exact (((film_coord z k 0).sub_const d.start).mul_const (shearEntry d j l)).const_add _

theorem wet_kinematics (j l : Axis) :
    advect (wet d a u b i) z j l =
      (wet d a u b i).ρ z * stretch (grad (wet d a u b i) z) ((wet d a u b i).F z) j l := by
  rw [advect,Fin.sum_univ_four,wet_grad]
  simp only [wet_dF,stretch,Fin.sum_univ_three]
  simp +decide [basis,Pi.single_apply,mass,wet,shearEntry,eye]
  by_cases hj : j = 2 <;> by_cases hl : l = 1 <;> simp [hj,hl,Ne.symm]

theorem flux_dx :
    dx 2 (fluidFlux d b) z = fluidRate d + drift d (z 0)^2 := by
  have h := along ((flux_smooth d b).differentiable le_rfl z) 2
  have g := (((film_coord z 2 2).add_const (if b then 0 else (-1 : ℝ))).const_mul
    (fluidRate d + drift d (z 0)^2)).add_const (sign b * jointRate d)
  apply h.unique
  simpa +decide [fluidFlux,y,ray,basis,Pi.single_apply] using g

/-- A specific quantity carried by the phases and a transverse flux. -/
def crossCurrent (B : Body) (s g : Scalar) : Current :=
  fun k x => mass B k x * s x + if k = 2 then g x else 0

theorem wet_cross (s g : Scalar) (hs : DifferentiableAt ℝ s z)
    (hg : DifferentiableAt ℝ g z) :
    divergence (crossCurrent (wet d a u b i) s g) z =
      a.ρ * Pulse.material u (lateral d b i) s z + dx 2 g z := by
  let B := wet d a u b i
  have h := wet_regular d a u b i z
  have e (k : Slot) : dx k (crossCurrent B s g k) z =
      dx k (fun x => mass B k x * s x) z + if k = 2 then dx 2 g z else 0 := by
    unfold crossCurrent
    by_cases hk : k = 2
    · subst k
      simp only [if_true,dx,B]
      rw [fderiv_add ((h.m 2).mul hs) hg,ContinuousLinearMap.add_apply]
    · simp only [hk,if_false,add_zero]
  rw [← wet_convection d a u b i z s hs]
  change divergence (crossCurrent B s g) z = _
  simp only [divergence,e,sum_add_distrib,sum_ite_eq',mem_univ,if_true,B]

theorem wet_heat :
    divergence (thermal (wet d a u b i)) z = a.ρ * (fluidRate d + drift d (z 0)^2) := by
  let B := wet d a u b i
  have hq : thermal B = crossCurrent B B.e (fun x => a.ρ * fluidFlux d b x) := by
    funext k x
    fin_cases k <;> rfl
  have he : DifferentiableAt ℝ B.e z := differentiableAt_const _
  have hm : Pulse.material u (lateral d b i) B.e z = 0 := by
    simp [Pulse.material,B,wet,Pulse.branch,Pulse.body,dx]
  change divergence (thermal B) z = _
  rw [hq,wet_cross d a u b i z _ _ he
    (((flux_smooth d b).differentiable le_rfl z).const_mul _),hm,
    Chart.product (differentiableAt_const _) ((flux_smooth d b).differentiable le_rfl z),
    flux_dx]
  simp [dx]

theorem wet_power :
    energySource (bath d a u b) z i +
      (∑ j, resistance (bath d a u b) z i j * (wet d a u b i).v z j) =
      a.ρ * drift d (z 0)^2 := by
  rw [← wet_drag d a u b i z,PhaseDrag.local_power]
  have e : PhaseDrag.lap ((bath d a u b).exchange z)
      (fun j => ((bath d a u b).phase j).θ z) i = 0 := by
    simp [bath,PhaseDrag.lap]
  rw [energySource,e,sub_zero,PhaseAffine.dot]
  simp only [mul_comm (resistance _ _ _ _)]
  change -_ / 2 + (∑ j, velocities (bath d a u b) z i j *
    resistance (bath d a u b) z i j) = _
  unfold resistance
  ring

theorem wet_energy :
    divergence (total (wet d a u b i)) z = energySource (bath d a u b) z i := by
  have h := residual (wet_regular d a u b i z) (resistance (bath d a u b) z i)
    (energySource (bath d a u b) z i)
  simp only [wet_heat,wet_work,wet_loss,defect,wet_continuity,wet_impulse,wet_kinematics,
    neg_add_cancel,sub_self,contract,mul_zero,zero_mul,sum_const_zero] at h
  linarith only [h,wet_power d a u b i z]

theorem bath_system : System (bath d a u b) z := by
  refine ⟨⟨?_,?_⟩,⟨fun _ _ => rfl,fun _ _ => le_rfl⟩,fun r =>
    ⟨wet_regular d a u b r z,a.density,(mul_pos d.viscosity a.density).le,le_rfl,
      wet_continuity d a u b r z,wet_impulse d a u b r z,wet_energy d a u b r z,
      wet_kinematics d a u b r z⟩⟩
  · intro r j
    simp only [bath,eq_comm (a := r) (b := j)]
  · intro r j
    exact ite_nonneg le_rfl (half_pos a.density).le

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.wet_drag
#print axioms Kasumi.Impact.Film.wet_force
#print axioms Kasumi.Impact.Film.wet_continuity
#print axioms Kasumi.Impact.Film.wet_convection
#print axioms Kasumi.Impact.Film.wet_traction
#print axioms Kasumi.Impact.Film.wet_impulse
#print axioms Kasumi.Impact.Film.wet_dF
#print axioms Kasumi.Impact.Film.wet_kinematics
#print axioms Kasumi.Impact.Film.flux_dx
#print axioms Kasumi.Impact.Film.wet_cross
#print axioms Kasumi.Impact.Film.wet_heat
#print axioms Kasumi.Impact.Film.wet_power
#print axioms Kasumi.Impact.Film.wet_energy
#print axioms Kasumi.Impact.Film.bath_system
