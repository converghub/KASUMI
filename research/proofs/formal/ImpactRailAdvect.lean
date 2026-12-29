import ImpactRailFlux

/-! Mass transport, deformation and the divergence-free material columns. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine
open Film (sign film_coord)

variable (d : Drive) (a : Fluid) (u J : ℝ) (b i : Bool) (x : X)

open Finset

theorem continuity : divergence (mass (body d a u J b i)) x = 0 := by
  rw [divergence,Fin.sum_univ_four]
  change dx 0 (fun _ => a.ρ * 1) x + dx 1 (fun _ => a.ρ * u) x +
    dx 2 (fun _ => a.ρ * 0) x + dx 3 (fun x => a.ρ * shearSpeed d b i x) x = 0
  rw [Chart.product (differentiableAt_const _)
    ((speed_smooth d b i).differentiable le_rfl x) 3,speed_dx]
  simp +decide [dx,basis,Pi.single_apply]

theorem convection (f : Scalar) (hf : DifferentiableAt ℝ f x) :
    divergence (fun k x => mass (body d a u J b i) k x * f x) x =
      a.ρ * Pulse.material u (shearSpeed d b i) f x := by
  have h := regular d a u J b i x
  have e (k : Slot) := Chart.product (h.m k) hf k
  rw [divergence]
  simp only [e,sum_add_distrib,←mul_sum]
  rw [show (∑ k, dx k (mass (body d a u J b i) k) x) = 0 from continuity d a u J b i x,
    mul_zero,add_zero]
  exact Pulse.contraction a.g a.ρ a.P u (shearSpeed d b i) f x

theorem angle_gradient (k : Slot) (j l : Axis) :
    dF (body d a u J b i) k x j l =
      if j = 2 ∧ l = 1 then rate d x * basis k 0 + d.α * x 0 * basis k 2 else 0 := by
  fin_cases j <;> fin_cases l <;> simp +decide [dF,body,tilt,angle_dx,dx]
  exact angle_dx d x k

theorem kinematics (j l : Axis) :
    advect (body d a u J b i) x j l =
      (body d a u J b i).ρ x * stretch (grad (body d a u J b i) x)
        ((body d a u J b i).F x) j l := by
  rw [advect,Fin.sum_univ_four,gradient]
  simp only [angle_gradient,stretch,Fin.sum_univ_three]
  fin_cases j <;> fin_cases l <;>
    simp +decide [basis,Pi.single_apply,mass,body,shear,tilt]
  exact Or.inl (Or.inr rfl)

theorem solenoidal (l : Axis) : divergence (Piola.column (body d a u J b i) l) x = 0 := by
  rw [Piola.column_divergence]
  have h (j : Axis) : dx j.succ (fun z => (body d a u J b i).ρ z *
      (body d a u J b i).F z j l) x = 0 := by
    have he := Chart.product (differentiableAt_const (𝕜 := ℝ) (x := x) a.ρ)
      ((regular d a u J b i x).deform j l) j.succ
    rw [show (body d a u J b i).ρ = fun _ => a.ρ from rfl,he]
    have hd : dx j.succ (fun z => (body d a u J b i).F z j l) x =
        _ := angle_gradient d a u J b i x j.succ j l
    rw [hd]
    fin_cases j <;> simp +decide [basis,Pi.single_apply,dx]
  simp only [h,sum_const_zero]

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.continuity
#print axioms Kasumi.Impact.Atlas.Rail.convection
#print axioms Kasumi.Impact.Atlas.Rail.angle_gradient
#print axioms Kasumi.Impact.Atlas.Rail.kinematics
#print axioms Kasumi.Impact.Atlas.Rail.solenoidal
