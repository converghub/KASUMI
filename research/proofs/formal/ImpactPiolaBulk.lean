import CoupledCharts

/-! Conservative finite deformation in Eulerian coordinates. Each material
column has one spatial constraint and three time-dependent currents.
The exact residual keeps the constraint term even away from solutions. -/
noncomputable section
namespace Kasumi.Impact.Piola
open Coupled Finset

def column (B : Body) (A : Axis) : Current :=
  fun k z => Fin.cases 0 (fun j => B.ρ z * B.F z j A) k

def evolution (B : Body) (i A : Axis) : Current :=
  fun k z => mass B k z * B.F z i A - column B A k z * B.v z i

variable (B : Body) (z : X) (i j A : Axis)

theorem column_time : column B A 0 z = 0 := rfl

theorem column_space : column B A j.succ z = B.ρ z * B.F z j A := rfl

theorem evolution_time : evolution B i A 0 z = B.ρ z * B.F z i A := by
  simp [evolution,column,mass]

theorem evolution_space :
    evolution B i A j.succ z =
      B.ρ z * B.v z j * B.F z i A - B.ρ z * B.F z j A * B.v z i := rfl

theorem evolution_skew :
    evolution B i A j.succ z = -evolution B j A i.succ z := by
  rw [evolution_space,evolution_space]
  ring

theorem column_divergence :
    divergence (column B A) z = ∑ j : Axis, dx j.succ (fun x => B.ρ x * B.F x j A) z := by
  rw [divergence,Fin.sum_univ_succ]
  have e : column B A 0 = fun _ => 0 := rfl
  rw [e,show dx 0 (fun _ => 0) z = 0 by simp [dx],zero_add]
  rfl

variable {B z}

theorem column_diff (h : Regular B z) (A : Axis) (k : Slot) :
    DifferentiableAt ℝ (column B A k) z := by
  have hr : DifferentiableAt ℝ B.ρ z := by
    rw [show B.ρ = mass B 0 by funext x; simp [mass]]
    exact h.m 0
  cases k using Fin.cases with
  | zero => exact differentiableAt_const (0 : ℝ)
  | succ j => exact hr.mul (h.deform j A)

theorem evolution_diff (h : Regular B z) (i A : Axis) (k : Slot) :
    DifferentiableAt ℝ (evolution B i A k) z :=
  ((h.m k).mul (h.deform i A)).sub ((column_diff h A k).mul (h.velocity i))

theorem evolution_rate (h : Regular B z) (i A : Axis) (k : Slot) :
    dx k (evolution B i A k) z =
      (dx k (mass B k) z * B.F z i A + mass B k z * dF B k z i A) -
      (dx k (column B A k) z * B.v z i + column B A k z * dv B k z i) := by
  have d := ((along (h.m k) k).mul (along (h.deform i A) k)).sub
    ((along (column_diff h A k) k).mul (along (h.velocity i) k))
  rw [(along (evolution_diff h i A k) k).unique d,ray_zero]
  rfl

theorem column_stretch (B : Body) (z : X) (i A : Axis) :
    (∑ k, column B A k z * dv B k z i) = B.ρ z * stretch (grad B z) (B.F z) i A := by
  rw [Fin.sum_univ_succ,column_time,zero_mul,zero_add,stretch,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [column_space]
  unfold grad dv
  ring

theorem evolution_residual (h : Regular B z) (i A : Axis) :
    divergence (evolution B i A) z =
      divergence (mass B) z * B.F z i A + advect B z i A -
      (divergence (column B A) z * B.v z i +
        B.ρ z * stretch (grad B z) (B.F z) i A) := by
  simp only [divergence,evolution_rate h,sum_sub_distrib,sum_add_distrib,
    column_stretch,sum_mul,advect]

theorem kinematics_iff (h : Regular B z) (hm : divergence (mass B) z = 0)
    (A : Axis) (hc : divergence (column B A) z = 0) (i : Axis) :
    divergence (evolution B i A) z = 0 ↔
      advect B z i A = B.ρ z * stretch (grad B z) (B.F z) i A := by
  rw [evolution_residual h,hm,hc,zero_mul,zero_mul,zero_add,zero_add,sub_eq_zero]

variable {f : Vec} {s : ℝ}

theorem evolution_defect (h : Equations B z f s) (i A : Axis) :
    divergence (evolution B i A) z = -divergence (column B A) z * B.v z i := by
  rw [evolution_residual h.toRegular,h.continuity,h.kinematics]
  ring

theorem conservative (h : Equations B z f s) (A : Axis)
    (hc : divergence (column B A) z = 0) (i : Axis) :
    divergence (evolution B i A) z = 0 :=
  (kinematics_iff h.toRegular h.continuity A hc i).mpr (h.kinematics i A)

end Kasumi.Impact.Piola
#print axioms Kasumi.Impact.Piola.column_time
#print axioms Kasumi.Impact.Piola.column_space
#print axioms Kasumi.Impact.Piola.evolution_time
#print axioms Kasumi.Impact.Piola.evolution_space
#print axioms Kasumi.Impact.Piola.evolution_skew
#print axioms Kasumi.Impact.Piola.column_divergence
#print axioms Kasumi.Impact.Piola.column_diff
#print axioms Kasumi.Impact.Piola.evolution_diff
#print axioms Kasumi.Impact.Piola.evolution_rate
#print axioms Kasumi.Impact.Piola.column_stretch
#print axioms Kasumi.Impact.Piola.evolution_residual
#print axioms Kasumi.Impact.Piola.kinematics_iff
#print axioms Kasumi.Impact.Piola.evolution_defect
#print axioms Kasumi.Impact.Piola.conservative
