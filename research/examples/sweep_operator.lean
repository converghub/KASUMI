import sweep_secant
import sweep_formula
import sweep_heat

noncomputable section
namespace Kasumi.FreeBoundary.Material.Sweep
open Coupled hiding elastic
open Set Filter
open scoped Topology

open Kasumi.Reaction
variable {ι : Type*} [Fintype ι] {E : ι → Element} {x y : ℝ}

structure Driver where
  m : ℝ
  h : ℝ
  A : ℝ
  v : ℝ
  U : ℝ
  hm : 0 < m
  hh : 0 < h
  ha : 0 ≤ A

def residual (d : Driver) (E : ι → Element) (x : ℝ) :=
  2*d.m*(x-d.h*d.v) + d.h^2*(secant E x - d.A*push (d.U-x/d.h))

theorem assembly (hx : Safe E x) : secant E x = ∑ i, force (E i) x := by
  by_cases h : x = 0
  · simp [h,force_zero,secant,tangent]
  apply mul_right_cancel₀ h
  rw [secant_work,Finset.sum_mul,stored,stored,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => (force_work (hx i)).symm

theorem regular (d : Driver) (hx : Safe E x) : ContinuousAt (residual d E) x := by
  have h : Continuous (fun s => push (d.U-s/d.h)) :=
    push_continuous.comp (continuous_const.sub (continuous_id.div_const _))
  exact ((continuousAt_id.sub continuousAt_const).const_mul _).add
    (((secant_continuous hx).sub (h.continuousAt.const_mul d.A)).const_mul _)

theorem strong (d : Driver) (hx : Safe E x) (hy : Safe E y) (h : x ≤ y) :
    2*d.m*(y-x) ≤ residual d E y - residual d E x := by
  have hp : push (d.U-y/d.h) ≤ push (d.U-x/d.h) :=
    push_mono (sub_le_sub_left (div_le_div_of_nonneg_right h d.hh.le) d.U)
  have hg := mul_le_mul_of_nonneg_left
    (sub_le_sub (secant_mono hx hy h) (mul_le_mul_of_nonneg_left hp d.ha)) (sq_nonneg d.h)
  unfold residual
  linarith only [hg]

theorem residual_estimate (d : Driver) (hx : Safe E x) (hy : Safe E y) :
    2*d.m*|y-x| ≤ |residual d E y - residual d E x| := by
  rcases le_total x y with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (strong d hx hy h).trans (le_abs_self _)
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),abs_sub_comm]
    exact (strong d hy hx h).trans (le_abs_self _)

theorem trial_balance (d : Driver) (E : ι → Element) (x : ℝ) :
    Balanced (kinetic d.m d.v + stored E 0)
      (kinetic d.m (2*(x/d.h)-d.v) + stored E x)
      (receiver d.U (x/d.h) (d.h*d.A) (residual d E x * (x/d.h)/d.h)) := by
  have hp := d.hh
  apply receiver_balance
  unfold kinetic residual
  have he := secant_work E x
  rw [show stored E x = secant E x * x + stored E 0 by linarith only [he]]
  field_simp
  ring

end Kasumi.FreeBoundary.Material.Sweep
end
#print axioms Kasumi.FreeBoundary.Material.Sweep.assembly
#print axioms Kasumi.FreeBoundary.Material.Sweep.regular
#print axioms Kasumi.FreeBoundary.Material.Sweep.strong
#print axioms Kasumi.FreeBoundary.Material.Sweep.residual_estimate
#print axioms Kasumi.FreeBoundary.Material.Sweep.trial_balance
