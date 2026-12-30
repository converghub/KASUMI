import ImpactRailAdvect
import ImpactRailDrag
import CoupledFront

/-! The y-gradient of shear stress accelerates both streams. The
longitudinal stress and the time-dependent zz normal stress make no
contribution to the momentum divergence in the open branches. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine
open Film (sign film_coord)

variable (d : Drive) (a : Fluid) (u J : ℝ) (b i : Bool) (x : X)

open Finset

theorem traction_rate (j : Axis) :
    divergence (traction (body d a u J b i) j) x =
      if j = 2 then a.ρ * d.ν * d.α else 0 := by
  have hz : dx 3 (stressZZ d a b) x = 0 := by
    have h : ContDiff ℝ 1 (stressZZ d a b) :=
      contDiff_const.add (contDiff_const.mul (contDiff_const.mul ((angle_smooth d).pow 2)))
    apply Crossing.unchanged x (h.differentiable le_rfl x)
    intro t
    simp +decide [stressZZ,angle,ray,basis,Pi.single_apply]
  have hy (k : Slot) : dx k (stressYZ d a) x = a.ρ * d.ν * (d.α * basis k 2) := by
    have h : ContDiff ℝ 1 (stressYZ d a) :=
      contDiff_const.mul (contDiff_const.mul (contDiff_apply ℝ ℝ (2 : Slot)))
    exact (along (h.differentiable le_rfl x) k).unique
      (((film_coord x k 2).const_mul d.α).const_mul _)
  let B := body d a u J b i
  have e (l : Axis) : traction B j l.succ = fun z => tensor d a b z j l := by
    funext z
    exact congrFun (congrFun (stress_tensor d a u J b i z) j) l
  have c : traction B j 0 = fun _ => 0 := rfl
  change divergence (traction B j) x = _
  rw [divergence,Fin.sum_univ_succ,c]
  simp only [e,Fin.sum_univ_three]
  have dc (y : ℝ) (k : Slot) : dx k (fun _ => y) x = 0 := by simp [dx]
  fin_cases j <;> simp +decide [tensor,dc,hy,hz,basis,Pi.single_apply]

theorem impulse (j : Axis) :
    divergence (momentum (body d a u J b i) j) x = -resistance (pair d a u J b) x i j := by
  let B := body d a u J b i
  have h := regular d a u J b i x
  have e (k : Slot) : dx k (momentum B j k) x =
      dx k (fun z => mass B k z * B.v z j) x - dx k (traction B j k) x := by
    have ht := (traction_smooth d a u J b i j k).differentiable le_rfl x
    unfold momentum dx
    rw [fderiv_sub ((h.m k).mul (h.velocity j)) ht,ContinuousLinearMap.sub_apply]
  change divergence (momentum B j) x = _
  simp only [divergence,e,sum_sub_distrib]
  rw [←divergence,←divergence,convection d a u J b i x _ (h.velocity j),
    traction_rate,force]
  fin_cases j
  · simp [Pulse.material,B,body,axial,dx]
  · simp [Pulse.material,B,body,axial,dx]
  change a.ρ * Pulse.material u (shearSpeed d b i) (shearSpeed d b i) x - _ = _
  simp +decide [Pulse.material,speed_dx,basis,Pi.single_apply]
  ring

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.traction_rate
#print axioms Kasumi.Impact.Atlas.Rail.impulse
