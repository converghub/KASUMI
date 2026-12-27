import HigherHarmonic

/-! Exact algebraic visibility for all higher powers originating at the pressure floor. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {v w : ℝ} {ι : Type}

theorem accumulated (N k : ℕ) (φ : ℝ) (hv : Admits a v) :
    testSum (ringTrain (chart a v) N φ).points (power N k a.lo 0) =
      (-1:ℝ)^N*((v-a.lo)/4)^k * energy N k φ := by
  rw [power_zero,ringTrain,grid_sum,energy,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc,wave,←mul_pow]
  congr 2
  rw [midpoint,span,end_eq hv]
  change (v+a.lo)/2 + (-((v-a.lo)/2))*_ -a.lo=_
  ring

theorem formula (hn : 0<N) (k : ℕ) (hv : Admits a v) :
    arc a N (power N k a.lo) v=(coefficient N k:ℝ)*((v-a.lo)/4)^k := by
  rw [arc,extremum,diff,accumulated N k _ hv,accumulated N k _ hv,←closed hn]
  ring

theorem vanishes (hk : k<N) : coefficient N k=0 := by
  unfold coefficient
  refine Finset.sum_eq_zero ?_
  intro i hi
  have hu := Finset.mem_range.mp hi
  have he : 0 < aliasIndex N k i := by unfold aliasIndex;omega
  have hh : aliasIndex N k i < ((2*N:ℕ):ℤ) := by unfold aliasIndex;omega
  rw [mask,if_neg (fun hd => (not_le_of_gt hh) (Int.le_of_dvd he hd))]

theorem strict (hn : 0<N) (hk : N≤k) (hv : Admits a v)
    (hw : Admits a w) (hh : v<w) :
    arc a N (power N k a.lo) v < arc a N (power N k a.lo) w := by
  rw [formula hn _ hv,formula hn _ hw]
  have hp : (0:ℝ)<coefficient N k := by exact_mod_cast positive_coefficient hn hk
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (by linarith only [hh])
    (by linarith only [hv.1]) (by omega)) hp

end Kasumi.Buried.Moment.Higher
#print axioms Kasumi.Buried.Moment.Higher.accumulated
#print axioms Kasumi.Buried.Moment.Higher.formula
#print axioms Kasumi.Buried.Moment.Higher.vanishes
#print axioms Kasumi.Buried.Moment.Higher.strict
