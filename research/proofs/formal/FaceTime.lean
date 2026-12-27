import FaceHeat

/-! Endpoint evaluation of the conservative finite-volume rates.
Residuals are integrated increments. A zero residual work does not
certify the vanishing of the residuals or the error of the solution. -/
noncomputable section
namespace Kasumi.FaceTime
open FaceHeat Finset PhaseDrag PhaseAffine

variable {C F I A : Type*} [Fintype C] [Fintype F] [Fintype I] [Fintype A]
  (old new : State C I A) (f : Flux C F I A) (τ : ℝ)

def massResidual (c : C) (i : I) :=
  new.m c i - old.m c i - τ * massRate f c i
def momentumResidual (c : C) (i : I) (a : A) :=
  new.m c i * new.u c i a - old.m c i * old.u c i a - τ * momentumRate new f c i a
def energyResidual (c : C) (i : I) :=
  new.E c i - old.E c i - τ * energyRate new f c i

structure Exact : Prop where
  mass : ∀ c i, massResidual old new f τ c i = 0
  momentum : ∀ c i a, momentumResidual old new f τ c i a = 0
  energy : ∀ c i, energyResidual old new f τ c i = 0

def timeLoss :=
  ∑ i, ∑ a, ∑ c, old.m c i * (new.u c i a - old.u c i a)^2 / 2
def kineticResidual (c : C) (i : I) (a : A) :=
  new.u c i a * momentumResidual old new f τ c i a -
    (new.u c i a)^2 / 2 * massResidual old new f τ c i
def residualWork :=
  (∑ c, ∑ i, energyResidual old new f τ c i) -
    ∑ i, ∑ a, ∑ c, kineticResidual old new f τ c i a

theorem work_cells :
    residualWork old new f τ = ∑ c, ∑ i,
      (energyResidual old new f τ c i - dot (new.u c i) (momentumResidual old new f τ c i)
        + PhaseDrag.sq (new.u c) i / 2 * massResidual old new f τ c i) := by
  have hs : (∑ i, ∑ a, ∑ c, kineticResidual old new f τ c i a) =
      ∑ c, ∑ i, ∑ a, kineticResidual old new f τ c i a := by
    rw [sum_comm (f:=fun c i => ∑ a, kineticResidual old new f τ c i a)]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [residualWork,hs,←sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [dot,PhaseDrag.sq,kineticResidual,sum_sub_distrib,div_eq_mul_inv,sum_mul]
  ring

omit [Fintype C] [Fintype A] in
theorem kinetic_cell (c : C) (i : I) (a : A) :
    new.m c i * (new.u c i a)^2 / 2 - old.m c i * (old.u c i a)^2 / 2 =
    τ * cellKineticRate new f c i a + kineticResidual old new f τ c i a -
      old.m c i * (new.u c i a - old.u c i a)^2 / 2 := by
  unfold cellKineticRate kineticResidual momentumResidual massResidual
  ring

theorem kinetic_change (hk : ∀ c, Symm (f.k c)) :
    kinetic new - kinetic old =
      τ * (-drag new f - pressure new f - dissipation new f)
        + (∑ i, ∑ a, ∑ c, kineticResidual old new f τ c i a) - timeLoss old new := by
  rw [←kinetic_balance new f hk,kinetic,kinetic,timeLoss]
  simp only [mul_sum,←sum_add_distrib,←sum_sub_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => sum_congr rfl fun c _ =>
    kinetic_cell old new f τ c i a

theorem total_change (hk : ∀ c, Symm (f.k c)) (hh : ∀ c, Symm (f.h c)) :
    total new - total old = ∑ c, ∑ i, energyResidual old new f τ c i := by
  simp only [total,energyResidual,sum_sub_distrib,←mul_sum,energy_balance new f hk hh,
    mul_zero,sub_zero]

theorem step (hk : ∀ c, Symm (f.k c)) (hh : ∀ c, Symm (f.h c)) :
    internal new - internal old =
      τ*(drag new f + pressure new f + dissipation new f) +
        timeLoss old new + residualWork old new f τ := by
  rw [internal,internal,sub_sub_sub_comm,total_change old new f τ hk hh,
    kinetic_change old new f τ hk,residualWork]
  ring

variable {old new f τ}

theorem nonnegative (new : State C I A) (hm : ∀ c i, 0 < old.m c i) :
    0 ≤ timeLoss old new :=
  sum_nonneg fun i _ => sum_nonneg fun _ _ => sum_nonneg fun c _ =>
    div_nonneg (mul_nonneg (hm c i).le (sq_nonneg _)) (by norm_num)

theorem zero_iff (new : State C I A) (hm : ∀ c i, 0 < old.m c i) :
    timeLoss old new = 0 ↔ new.u = old.u := by
  have hp (c : C) (i : I) (a : A) := div_nonneg
    (mul_nonneg (hm c i).le (sq_nonneg (new.u c i a - old.u c i a))) (by norm_num : (0:ℝ) ≤ 2)
  constructor
  · intro h
    funext c i a
    have hi := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun a _ =>
      sum_nonneg fun c _ => hp c i a)).mp h i (mem_univ i)
    have ha := (sum_eq_zero_iff_of_nonneg
      (fun a _ => sum_nonneg fun c _ => hp c i a)).mp hi a (mem_univ a)
    have hc := (sum_eq_zero_iff_of_nonneg (fun c _ => hp c i a)).mp ha c (mem_univ c)
    have hz := (div_eq_zero_iff.mp hc).resolve_right (by norm_num)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left (hm c i).ne'))
  intro h
  simp [timeLoss,h]

theorem vanishes (h : Exact old new f τ) : residualWork old new f τ = 0 := by
  simp [residualWork,kineticResidual,h.energy,h.mass,h.momentum]

theorem resolved (h : Exact old new f τ) (hk : ∀ c, Symm (f.k c))
    (hh : ∀ c, Symm (f.h c)) :
    internal new - internal old =
      τ*(drag new f + pressure new f + dissipation new f) + timeLoss old new := by
  rw [step old new f τ hk hh,vanishes h,add_zero]

theorem boost (old new : State C I A) (b : A → ℝ) :
    timeLoss {old with u := fun c i a => old.u c i a + b a}
      {new with u := fun c i a => new.u c i a + b a} = timeLoss old new := by
  simp only [timeLoss,add_sub_add_right_eq_sub]

end Kasumi.FaceTime
#print axioms Kasumi.FaceTime.work_cells
#print axioms Kasumi.FaceTime.kinetic_cell
#print axioms Kasumi.FaceTime.kinetic_change
#print axioms Kasumi.FaceTime.total_change
#print axioms Kasumi.FaceTime.step
#print axioms Kasumi.FaceTime.nonnegative
#print axioms Kasumi.FaceTime.zero_iff
#print axioms Kasumi.FaceTime.vanishes
#print axioms Kasumi.FaceTime.resolved
#print axioms Kasumi.FaceTime.boost
