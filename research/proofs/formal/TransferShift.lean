import HigherCutoff
import TransferCoefficients

/-! Translate a power sensor about an arbitrary origin. No approximate trigonometric evaluations occur. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {v w : ℝ} {ι : Type}

variable {B C d r t : ℝ}


def gain {R : Type} [Semiring R] (N k : ℕ) (s : R) (j : ℕ) :=
  (k.choose j:R)*s^(k-j)*(coefficient N j:R)
def sense {R : Type} [Semiring R] (N k : ℕ) (s d : R) :=
  ∑ j∈Finset.range (k+1), gain N k s j*d^j

theorem translate (N k : ℕ) (o l x : ℝ) :
    power N k o 0 x = ∑ j∈Finset.range (k+1),
      (k.choose j:ℝ)*(l-o)^(k-j)*power N j l 0 x := by
  simp only [power_zero]
  rw [show x-o=x-l+(l-o) by ring,add_pow,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem train_shift (s : List ℝ) (N k : ℕ) (o l : ℝ) :
    testSum s (power N k o 0) = ∑ j∈Finset.range (k+1),
      (k.choose j:ℝ)*(l-o)^(k-j)*testSum s (power N j l 0) := by
  induction s with
  | nil => simp [testSum]
  | cons b s ih =>
    simp only [testSum,List.map_cons,List.sum_cons] at ih ⊢
    rw [translate N k o l,ih,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_add]

theorem formula_any (hn : 0<N) (k : ℕ) (o : ℝ) (hv : Admits a v) :
    arc a N (power N k o) v=sense N k (a.lo-o) ((v-a.lo)/4) := by
  rw [arc,extremum,diff,train_shift _ _ _ _ a.lo,train_shift _ N k o a.lo,
    ←Finset.sum_sub_distrib,sense]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [←mul_sub,gain,mul_assoc _ (coefficient N j:ℝ),←formula hn j hv]
  rfl

theorem top (N k : ℕ) (x : ℝ) : gain N k x k=coefficient N k := by simp [gain]

theorem gain_nonneg (N k j : ℕ) (hx : 0≤x) : 0 ≤ gain N k x j := by
  unfold gain;positivity

theorem blind (hk : k<N) (x y : ℝ) : sense N k x y=0 := by
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [gain,vanishes (show j<N from lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hk)]
  simp

end Kasumi.Buried.Moment.Higher.Transfer
#print axioms Kasumi.Buried.Moment.Higher.Transfer.translate
#print axioms Kasumi.Buried.Moment.Higher.Transfer.train_shift
#print axioms Kasumi.Buried.Moment.Higher.Transfer.formula_any
#print axioms Kasumi.Buried.Moment.Higher.Transfer.top
#print axioms Kasumi.Buried.Moment.Higher.Transfer.gain_nonneg
#print axioms Kasumi.Buried.Moment.Higher.Transfer.blind
