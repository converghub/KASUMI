import BuriedFVEquations

/-! Coercive weighted norm for arbitrary candidate states, independent of the two-coordinate representation. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

open PhaseDrag

def weight (a : Range) (i : I) := j i*density a
def norm2 (a : Range) (v : I → ℝ) := ∑ i, weight a i*(v i)^2
def diss (k : I → I → ℝ) (v : I → ℝ) := ∑ i, v i*lap k v i

theorem weight_pos (a : Range) (i : I) : 0 < weight a i :=
  mul_pos (SlipShock.j_pos i) (density_pos a)

theorem response {k : I → I → ℝ} (hk : Law k) (v : I → ℝ) :
    2*diss k v = ∑ i, ∑ l, k i l*(v i-v l)^2 := by
  let f := fun i l => v i*(k i l*(v i-v l))
  have hu : (∑ i, ∑ l, f l i) = diss k v := by
    rw [sum_comm]
    simp only [f,diss,lap,mul_sum]
  have hh : (∑ i, ∑ l, f i l) = diss k v := by simp only [f,diss,lap,mul_sum]
  rw [two_mul,←hh]
  conv_lhs => rhs; rw [hh,←hu]
  simp only [←sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  unfold f
  rw [hk.1 i l]
  ring

theorem dissipative {k : I → I → ℝ} (hk : Law k) (v : I → ℝ) : 0 ≤ diss k v := by
  have hu : 0 ≤ ∑ i, ∑ l, k i l*(v i-v l)^2 :=
    sum_nonneg fun i _ => sum_nonneg fun l _ => mul_nonneg (hk.2 i l) (sq_nonneg _)
  linarith only [response hk v,hu]

theorem zero_norm {a : Range} {u v : I → ℝ} (h : norm2 a (u-v) ≤ 0) : u = v := by
  have he i : weight a i*((u-v) i)^2 ≤ norm2 a (u-v) :=
    single_le_sum (f:=fun i => weight a i*((u-v) i)^2)
      (fun j _ => mul_nonneg (weight_pos a j).le (sq_nonneg _)) (mem_univ i)
  funext i
  have hs := le_of_mul_le_mul_left (by rw [mul_zero]; exact (he i).trans h :
    weight a i*((u-v) i)^2 ≤ weight a i*0) (weight_pos a i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hs (sq_nonneg _)))

theorem lap_diff (k : I → I → ℝ) (x y : I → ℝ) (i : I) :
    lap k (x-y) i = lap k x i - lap k y i := by
  rw [lap,lap,lap,←sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  simp only [Pi.sub_apply]
  ring

theorem lap_centre (k : I → I → ℝ) (x : I → ℝ) (B : ℝ) (i : I) :
    lap k (fun l => x l-B) i = lap k x i := by
  simp [lap]

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.weight_pos
#print axioms Kasumi.BuriedFV.response
#print axioms Kasumi.BuriedFV.dissipative
#print axioms Kasumi.BuriedFV.zero_norm
#print axioms Kasumi.BuriedFV.lap_diff
#print axioms Kasumi.BuriedFV.lap_centre
