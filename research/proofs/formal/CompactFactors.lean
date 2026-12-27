import CompactRatio
import CompactScatter

/-! The compactifying scale is rational. The slope bound is strictly below 10/7 for every finite order. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer.Compact
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z B s c t q r u v : ℝ} {f g : ℕ → ℝ}

def slope0 {R : Type} [_root_.Field R] (n : ℕ) := (2*(n:R)^2+1)/12
def lens {R : Type} [_root_.Field R] (n : ℕ) :=
  (14*(n:R)^4+20*(n:R)^2+11)/(60*(2*(n:R)^2+1))

theorem lens_pos (N : ℕ) : (0:ℝ)<lens N := by unfold lens;positivity
theorem slope_pos (N : ℕ) : (0:ℝ)<slope0 N := by unfold slope0;positivity

theorem factor (N : ℕ) : slope0 (R:=ℝ) N/lens N<10/7 := by
  rw [div_lt_iff₀ (lens_pos N),slope0,lens]
  have hh : 0<2*(N:ℝ)^2+1 := by positivity
  rw [←mul_div_assoc,lt_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (N:ℝ)]

theorem rate_zero (hn : 0<N) : rate N 0=slope0 N := by
  rw [rate,slope0,Nat.cast_zero];field_simp;ring

theorem ratio_of_rates (N : ℕ) : slope0 (R:=ℝ) N-rate N 1/2=lens N := by
  rw [slope0,lens,rate,Nat.cast_one];field_simp;ring

theorem linear (hn : 0<N) : tilt (entries N) 0=4*N*slope0 N := by
  rw [quotient hn,rate_zero hn,entry_zero]

theorem quadratic (hn : 0<N) :
    tilt (tilt (entries N)) 0=4*N*slope0 N*rate N 1 := by
  rw [tilt,quotient hn 1]
  have he := linear hn
  rw [tilt,Nat.cast_zero,zero_add,one_mul,Nat.zero_add] at he
  rw [he,Nat.cast_zero,zero_add,one_mul]

theorem sequence (hn : 0<N) : Ultra (entries N) := by
  intro i j hij
  by_cases hj : j≤N
  · have hi : 0≤entries N i := Nat.cast_nonneg _
    have ht : 0≤entries N j := Nat.cast_nonneg _
    rw [quotient hn,quotient hn]
    linarith only [mul_le_mul_of_nonneg_left (decreases hn hij hj) (mul_nonneg hi ht)]
  rw [tilt,limit_coef (by omega : N<j+1),limit_coef (by omega : N<j)];simp

end Kasumi.Buried.Moment.Higher.Transfer.Compact
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.lens_pos
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.slope_pos
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.factor
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.rate_zero
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.ratio_of_rates
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.linear
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.quadratic
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.sequence
