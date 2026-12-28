import DeepFloorQuote

noncomputable section
namespace Kasumi.Grid.Deep.Tide.Profile
open Finset Real Large Extra


/-- Scalar tilt coefficients use a common denominator, inclusive of the
43 population steps from the centre to either extreme. -/
def denom : ℕ := 2150000000
def unit : ℕ := 1000000000000000000
def base : ℕ := 32*denom
def numerator (y : ℕ) : ℕ := 6*base^3+6*y*base^2+3*y^2*base+y^3
def denominator : ℕ := 6*base^3

/-- Upper bound after multiplying by the integer coefficient. Only integer
operations are needed for the final check. -/
def discounted (c y : ℕ) : ℕ := c*denominator^32 / (numerator y)^32 + 1

theorem round_up {a b : ℕ} (hb : 0 < b) :
    (a:ℝ)/b ≤ ((a/b+1:ℕ):ℝ) := by
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast ((Nat.lt_mul_div_succ a hb).trans_eq (mul_comm ..)).le

theorem lower_cubic (y : ℕ) :
    (numerator y:ℝ)/denominator ≤ exp (y/(32*(denom:ℝ))) := by
  refine le_trans ?_ (sum_le_exp_of_nonneg (by positivity) 4)
  norm_num [numerator,denominator,base,denom,sum_range_succ,Nat.factorial]
  exact le_of_eq (by ring)

theorem discount_le (c y : ℕ) :
    c*exp (-(y/(denom:ℝ))) ≤ discounted c y := by
  have hn : 0 < numerator y := by
    exact Nat.lt_of_lt_of_le (show 0 < 6*base^3 by decide)
      (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))
  have hd : 0 < denominator := by decide
  have he := pow_le_pow_left₀ (by positivity) (lower_cubic y) 32
  rw [div_pow,← exp_nat_mul,show (32:ℕ)*(y/(32*(denom:ℝ))) = y/(denom:ℝ) by
    norm_num; ring] at he
  rw [exp_neg]
  apply le_trans _ (round_up (a:=c*denominator^32) (pow_pos hn 32))
  refine (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) he)
    (Nat.cast_nonneg (α:=ℝ) c)).trans_eq ?_
  rw [inv_div,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,mul_div_assoc]

structure Ray where
  c : ℕ
  a : ℕ

def Ray.rate (r : Ray) (x : ℕ) :=
  discounted r.c (r.a*(86-x)) + discounted r.c (r.a*x)

def ratioAt (x : ℕ) := ((x:ℝ)-43)/43

end Kasumi.Grid.Deep.Tide.Profile
#print axioms Kasumi.Grid.Deep.Tide.Profile.discount_le
