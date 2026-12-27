import HigherPower
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! A half-turn shift removes alternating signs. Summation over the doubled grid keeps exactly one congruence class. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {v w : ℝ} {ι : Type}

open Complex (I)
open Real (pi)
variable {j i : ℕ} {z₀ : ℂ} {m : ℤ}

def unity (N : ℕ) := Complex.exp ((pi:ℂ)*I/N)
def node (N j : ℕ) := -(unity N)^j

theorem primitive (hn : 0<N) : IsPrimitiveRoot (unity N) (2*N) := by
  have hp : (N:ℂ)≠0 := by exact_mod_cast hn.ne'
  have he := Complex.isPrimitiveRoot_exp (2*N) (by omega)
  rw [show 2*(pi:ℂ)*I/(↑(2*N:ℕ):ℂ)=(pi:ℂ)*I/N by
    push_cast;field_simp [hp]; ring] at he
  exact he

theorem half_turn (hn : 0<N) : (unity N)^N = -1 := by
  rw [unity,←Complex.exp_nat_mul,mul_div_cancel₀ _ (by exact_mod_cast hn.ne' : (N:ℂ)≠0),Complex.exp_pi_mul_I]

theorem node_ne (N j : ℕ) : node N j≠0 := neg_ne_zero.mpr (pow_ne_zero _ (Complex.exp_ne_zero _))

theorem cycle (hn : 0<N) (j : ℕ) : node N j=(unity N)^(N+j) := by
  rw [node,pow_add,half_turn hn,neg_one_mul]

theorem node_to_N (hn : 0<N) (j : ℕ) : node N j ^ N=(-1:ℂ)^N*(-1:ℂ)^j := by
  rw [node,neg_eq_neg_one_mul,mul_pow,←pow_mul,mul_comm j N,pow_mul,half_turn hn]

theorem frequency (hn : 0<N) (m : ℤ) :
    ∑ j∈Finset.range (2*N),node N j^m =
      if ((2*N:ℕ):ℤ)∣m then (↑(2*N:ℕ):ℂ) else 0 := by
  have hh := primitive hn
  have hr (j : ℕ) : node N j^m = (unity N^m)^N*(unity N^m)^j := by
    rw [cycle hn,←zpow_natCast,←zpow_mul,mul_comm,zpow_mul,zpow_natCast,pow_add]
  simp only [hr,←Finset.mul_sum]
  split
  · rename_i h
    rw [(hh.zpow_eq_one_iff_dvd m).mpr h]
    simp
  rename_i h
  have hz : unity N^m≠1 := mt (hh.zpow_eq_one_iff_dvd m).mp h
  have hs : ∑ j∈Finset.range (2*N),(unity N^m)^j=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hz)
    rw [mul_zero,mul_geom_sum,←zpow_natCast,←zpow_mul,mul_comm,zpow_mul,zpow_natCast,hh.pow_eq_one,
      one_zpow,sub_self]
  rw [hs,mul_zero]

end Kasumi.Buried.Moment.Higher
#print axioms Kasumi.Buried.Moment.Higher.primitive
#print axioms Kasumi.Buried.Moment.Higher.half_turn
#print axioms Kasumi.Buried.Moment.Higher.node_ne
#print axioms Kasumi.Buried.Moment.Higher.cycle
#print axioms Kasumi.Buried.Moment.Higher.node_to_N
#print axioms Kasumi.Buried.Moment.Higher.frequency
