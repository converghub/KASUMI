import CompactDerivative
import CompactPascal

/-! Monotone ratios of successive exponential generating coefficients. The endpoints are evaluated without real-root arguments. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer.Compact
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z B s c t q r u v : ℝ} {f g : ℕ → ℝ}

theorem entry_zero (N : ℕ) : entries N 0=4*N := by simp [entries,coef]
theorem entry_step (N j : ℕ) : entries N (j+1)=column N j+4*column N (j+1) :=
  by simp [entries,coef,term,column]

theorem tilt_col (N j : ℕ) :
    tilt (entries N) j*(2*(j:ℝ)+3) = (2*(N:ℝ)^2+j+1)*column N j := by
  rw [tilt,entry_step]
  linear_combination 2*cross_col N j

theorem entry_col (N j : ℕ) :
    2*(2*(N:ℝ)^2+j)*column N j=((N:ℝ)^2-(j:ℝ)^2)*entries N j := by
  cases j with
  | zero =>
    rw [entry_zero,column,base_term,Nat.cast_zero];ring
  | succ j =>
    rw [entry_step,Nat.cast_add,Nat.cast_one]
    linear_combination cross_col N j

theorem quotient (hn : 0<N) (j : ℕ) :
    tilt (entries N) j=entries N j*rate N j := by
  have ha : 0 < (N:ℝ) := by positivity
  unfold rate
  field_simp
  linear_combination 2*(2*(N:ℝ)^2+j)*tilt_col N j + (2*(N:ℝ)^2+j+1)*entry_col N j

theorem decompose (hn : 0<N) (j : ℕ) :
    rate N j = ((N:ℝ)^2-(j:ℝ)^2) * (1+1/(2*(N:ℝ)^2+j)) * (1/(2*(2*j+3))) := by
  have ha : 0 < (N:ℝ) := by positivity
  unfold rate;field_simp;ring_nf;simp

theorem decreases (hn : 0<N) (hij : i≤j) (hj : j≤N) : rate N j≤rate N i := by
  have he : (i:ℝ)≤j := by exact_mod_cast hij
  have hh : (j:ℝ)≤N := by exact_mod_cast hj
  have hf := pow_le_pow_left₀ (Nat.cast_nonneg i) he 2
  have hg := pow_le_pow_left₀ (Nat.cast_nonneg j) hh 2
  rw [decompose hn,decompose hn]
  refine mul_le_mul ?_ (one_div_le_one_div_of_le (by positivity) (by linarith only [he]))
    (by positivity) (mul_nonneg (sub_nonneg.mpr (hf.trans hg)) (by positivity))
  exact mul_le_mul (sub_le_sub_left hf _) (add_le_add le_rfl
    (one_div_le_one_div_of_le (by positivity) (by linarith only [he]))) (by positivity)
    (sub_nonneg.mpr (hf.trans hg))

end Kasumi.Buried.Moment.Higher.Transfer.Compact
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.entry_zero
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.entry_step
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.tilt_col
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.entry_col
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.quotient
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.decompose
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.decreases
