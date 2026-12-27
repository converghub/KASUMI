import ConditionAffine

/-! For two pressures the sign is determined by the distance to the known mean and the parity. The symmetric binomial sum has nonnegative radial coefficients. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan
open Buried.Moment Buried.Moment.Higher

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : PressureScan.Data} {P : List Device} {S : List Band} {f : Device}
variable {grid : List ℚ} {η : ℚ}

variable {p q : Pol} {n : ℕ}

noncomputable def around (k : ℕ) (c d : ℝ) := (c-d)^k+(c+d)^k

theorem nonneg_terms (k : ℕ) (c d : ℝ) :
    around k c d =
      ∑ i ∈ Finset.range (k+1), ((-1:ℝ)^i+1) * (c^(k-i)*(k.choose i:ℝ))*d^i := by
  rw [around,sub_eq_add_neg,add_comm c (-d),add_comm c d,add_pow,add_pow,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [←neg_one_mul d,mul_pow]
  ring

theorem around_mono (k : ℕ) (hc : 0≤c) (hx : 0≤x) (hxy : x≤y) :
    around k c x≤around k c y := by
  rw [nonneg_terms,nonneg_terms]
  refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hx hxy i) (mul_nonneg ?_ (by positivity)))
  have hh : |(-1:ℝ)^i|≤1 := by simp
  linarith only [(abs_le.mp hh).1]

theorem around_neg (k : ℕ) (c d : ℝ) :
    around k (-c) d=(-1:ℝ)^k*around k c d := by
  rw [around,around,show -c-d = -1*(c+d) by ring,show -c+d= -1*(c-d) by ring,mul_pow,mul_pow]
  ring

theorem around_abs (k : ℕ) (c d : ℝ) : around k c |d|=around k c d := by
  rcases le_total 0 d with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,around,around,sub_neg_eq_add,←sub_eq_add_neg,add_comm]

def pairShift (o : Data) (f : Device) := (newtonRow o 1)/2-3-f.origin

def pairFlip (o : Data) (f : Device) := decide (pairShift o f<0 ∧ Odd f.degree)

theorem pair_flip (o : Data) (f : Device) (d : ℝ) :
    polarity (pairFlip o f)*around f.degree (pairShift o f) d=
    around f.degree |(pairShift o f:ℝ)| |d| := by
  rw [around_abs]
  by_cases hv : pairShift o f<0
  · rw [abs_of_neg (by exact_mod_cast hv : (pairShift o f:ℝ)<0),around_neg]
    rcases Nat.even_or_odd f.degree with he|he
    · have hn := Nat.not_odd_iff_even.mpr he
      simp [pairFlip,polarity,hn,he.neg_one_pow]
    simp [pairFlip,polarity,hv,he,he.neg_one_pow]
  rw [abs_of_nonneg (by exact_mod_cast le_of_not_gt hv : (0:ℝ)≤pairShift o f)]
  simp [polarity,pairFlip,hv]

end Kasumi.Condition
#print axioms Kasumi.Condition.nonneg_terms
#print axioms Kasumi.Condition.around_mono
#print axioms Kasumi.Condition.around_neg
#print axioms Kasumi.Condition.around_abs
#print axioms Kasumi.Condition.pair_flip
