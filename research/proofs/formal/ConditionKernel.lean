import ConditionNewton
import HigherPower

/-! A single table supplies every channel in the scan. The factor (−1)^N orders all powers in a common direction. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan
open Buried.Moment Buried.Moment.Higher

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}

def weight (N k j : ℕ) (o : ℚ) :=
  (-1:ℚ)^N*(-1)^k*(k.choose j)*(3+o)^(k-j)
def poly (a : Array Pol) (N k : ℕ) (o : ℚ) :=
  gather (fun i => scale (weight N k i o) (pick a i)) (k+1)

theorem shifted_monomial (p : ℝ) (N k : ℕ) (o : ℚ) :
    ∑ j ∈ Finset.range (k+1), (weight N k j o:ℝ)*(-(p+3))^j=
    power N k o 0 p := by
  have hh : p-(o:ℝ) = -1*(-(p+3)+(3+o)) := by ring
  rw [power_zero]
  dsimp only
  rw [hh,mul_pow,add_pow,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [weight,Rat.cast_mul,Rat.cast_neg,Rat.cast_one,Rat.cast_pow,Rat.cast_add,
    Rat.cast_ofNat,Rat.cast_natCast]
  ring

theorem shift_sum (l : List ℝ) (N k : ℕ) (o : ℚ) :
    ∑ j ∈ Finset.range (k+1), (weight N k j o:ℝ)*testSum l (fun p => (-(p+3))^j) =
      testSum l (power N k o 0) := by
  induction l with
  | nil => simp [testSum]
  | cons p l ih =>
    simp only [testSum,List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib] at ih ⊢
    rw [shifted_monomial,ih]

theorem trace_read (l : List ℝ) (j : ℕ) :
    tracePower (l.map node) j=(testSum l (fun p => (-(p+3))^j):ℂ) := by
  induction l with
  | nil => simp [tracePower,testSum]
  | cons p l ih =>
    simp only [tracePower,testSum,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,Complex.ofReal_add,Complex.ofReal_pow]
    rfl

theorem pulse (l : List ℝ) (hl : l.length=N) {w : ℕ → ℝ} (he : ∀ j, coeffs l j=w j) (k : ℕ) :
    moments N w k=testSum l (fun p => (-(p+3))^k) := by
  have hh := trace_exact (show (l.map node).length=N by rw [List.length_map,hl])
    (v:=w) (fun j => by rw [of_pressures,he]) k
  rw [trace_read] at hh
  exact Complex.ofReal_injective hh.symm

theorem response (A : Train a) (hl : A.points.length=N)
    (he : ∀ j, coeffs A.points j=put N (realRow v) x j)
    (o : ℚ) (hk : k≤m) :
    E (poly (bank N v m) N k o) x=testSum A.points (power N k o 0) := by
  rw [poly,gather_at,←shift_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [scaled,bank_at _ _ _ _ i (by have := Finset.mem_range.mp hi;omega),
    pulse A.points hl he]

end Kasumi.Condition
#print axioms Kasumi.Condition.shifted_monomial
#print axioms Kasumi.Condition.shift_sum
#print axioms Kasumi.Condition.trace_read
#print axioms Kasumi.Condition.pulse
#print axioms Kasumi.Condition.response
