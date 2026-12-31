import quad_window_moments
import quad_numeric_exp
import quad_account

/-! Recover exponential moments to prescribed accuracy, even near zero frequency. -/
noncomputable section

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

open Quadrature.Numeric

/-- A strict upper base-two exponent, including gains below one. -/
def guardBits (u : ℚ) := (⌊u⌋₊).log2 + 1

def unit (j : ℕ) : ℚ := 1 / 2^j

theorem guard_sufficient (u : ℚ) : u < 2^guardBits u := by
  have h : ⌊u⌋₊ < 2^guardBits u := by
    by_cases e : ⌊u⌋₊ = 0
    · rw [e]; positivity
    exact (Nat.log2_lt e).mp (Nat.lt_succ_self _)
  simpa using Nat.lt_of_floor_lt (a:=u) h

theorem unit_cast (j : ℕ) : (unit j:ℝ) = quantum j := by simp [unit,quantum]

theorem unit_pos (j : ℕ) : 0 < unit j := by unfold unit; positivity

theorem spend (u : ℚ) (j : ℕ) :
    (u:ℝ) * quantum (j+guardBits u) ≤ quantum j := by
  have h : (u:ℝ) < 2^(guardBits u) := by exact_mod_cast guard_sufficient u
  unfold quantum
  rw [pow_add,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left h.le (by positivity)

theorem choose {t : ℚ} (ht : 0 < t) (u : ℚ) :
    u * unit (guardBits (u/t)) < t := by
  have h := (div_lt_iff₀ ht).mp (guard_sufficient (u/t))
  rw [unit,← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity),mul_comm t]
  exact h

/-- Condition number for independent absolute errors on the two exponentials. -/
def amplification {K : Type*} [Field K] [LinearOrder K] [DecidableEq K] (r k : K) :=
  let a := k*r
  if k = 0 then 0 else |8*r / a^5| * (|a^2-3*a+3| + |a^2+3*a+3|)

def integralQ (r k : ℚ) (j : ℕ) : ℚ :=
  let n := j + guardBits (amplification r k)
  Window.expValue r k (exponential (k*r) n) (exponential (-(k*r)) n)

theorem amp_cast (r k : ℚ) :
    ((amplification r k:ℚ):ℝ) = amplification (r:ℝ) k := by
  by_cases h : k = 0
  · simp [h,amplification]
  simp [amplification,h]

theorem moment_rate (r k p m a b d : ℝ)
    (hp : |p-a| ≤ d) (hm : |m-b| ≤ d) :
    |Window.expValue r k p m - Window.expValue r k a b| ≤ amplification r k * d := by
  by_cases h : k = 0
  · simp [h,Window.expValue,amplification]
  simp only [Window.expValue,amplification,if_neg h]
  generalize k*r = w
  generalize 8*r/w^5 = u
  generalize w^2-3*w+3 = v
  generalize w^2+3*w+3 = z
  rw [show u*(p*v-m*z)-u*(a*v-b*z) = u*((p-a)*v-(m-b)*z) by ring,abs_mul,
    mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,add_mul,mul_comm |v|,mul_comm |z|]
  exact add_le_add (mul_le_mul_of_nonneg_right hp (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hm (abs_nonneg _))

theorem integral_spec (r k : ℚ) (j : ℕ) :
    |Window.moment r k - (integralQ r k j:ℝ)| ≤ quantum j := by
  let n := j + guardBits (amplification r k)
  have hp := exponential_spec (k*r) n
  have hm := exponential_spec (-(k*r)) n
  rw [Rat.cast_mul] at hp
  rw [Rat.cast_neg,Rat.cast_mul] at hm
  unfold integralQ
  dsimp only
  rw [Window.cast_exp_value,Window.moment]
  refine (moment_rate _ _ _ _ _ _ (quantum n) hp hm).trans ?_
  rw [← amp_cast]
  exact spend _ _

theorem exact_zero (r : ℚ) (j : ℕ) :
    integralQ r 0 j = 16*r/15 := by simp [integralQ,Window.expValue]

end Kasumi.Drive.Measurement

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

open Quadrature.Numeric

/-- Estimating the size from a one-unit approximation avoids a large-exponent
bound computed through a power of a high-denominator rational. -/
def preview (r k : ℚ) := |integralQ r k 0| + 1

def margin (r a b : ℚ) := preview r a + preview r b + 1

def productQ (r a b : ℚ) (j : ℕ) :=
  let n := j + guardBits (margin r a b)
  integralQ r a n * integralQ r b n

theorem quantum_le (n : ℕ) : quantum n ≤ 1 := by
  rw [quantum]
  exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))

theorem preview_spec (r k : ℚ) :
    |Window.moment r k| ≤ (preview r k:ℝ) := by
  have h := (abs_abs_sub_abs_le (Window.moment r k) (integralQ r k 0:ℝ)).trans
    ((integral_spec r k 0).trans (quantum_le 0))
  have t := (le_abs_self _).trans h
  simpa [preview,add_comm] using sub_le_iff_le_add.mp t

theorem product_error {x y u v p q e : ℝ} (hx : |x| ≤ p) (hy : |y| ≤ q)
    (hu : |x-u| ≤ e) (hv : |y-v| ≤ e) (he : e ≤ 1) :
    |x*y - u*v| ≤ (p+q+1)*e := by
  have h : |v| ≤ q+1 := by
    have t := (abs_abs_sub_abs_le y v).trans (hv.trans he)
    linarith [(abs_le.mp t).1]
  rw [show x*y-u*v=x*(y-v)+(x-u)*v by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have a := mul_le_mul hx hv (abs_nonneg _) ((abs_nonneg _).trans hx)
  have b := mul_le_mul hu h (abs_nonneg _) ((abs_nonneg _).trans hu)
  exact (add_le_add a b).trans_eq (by ring)

theorem product_spec (r a b : ℚ) (j : ℕ) :
    |Window.moment r a * Window.moment r b - (productQ r a b j:ℝ)| ≤ quantum j := by
  let n := j + guardBits (margin r a b)
  have h := product_error (preview_spec r a) (preview_spec r b)
    (integral_spec r a n) (integral_spec r b n) (quantum_le n)
  unfold productQ
  dsimp only
  rw [Rat.cast_mul]
  refine h.trans ?_
  simpa only [n,margin,Rat.cast_add,Rat.cast_one] using spend (margin r a b) j

theorem product_zero (r : ℚ) (j : ℕ) : productQ r 0 0 j = (16*r/15)^2 := by
  simp [productQ,exact_zero,pow_two]

end Kasumi.Drive.Measurement

end

#print axioms Kasumi.Drive.Measurement.guard_sufficient
#print axioms Kasumi.Drive.Measurement.unit_cast
#print axioms Kasumi.Drive.Measurement.unit_pos
#print axioms Kasumi.Drive.Measurement.spend
#print axioms Kasumi.Drive.Measurement.choose
#print axioms Kasumi.Drive.Measurement.amp_cast
#print axioms Kasumi.Drive.Measurement.moment_rate
#print axioms Kasumi.Drive.Measurement.integral_spec
#print axioms Kasumi.Drive.Measurement.exact_zero
#print axioms Kasumi.Drive.Measurement.quantum_le
#print axioms Kasumi.Drive.Measurement.preview_spec
#print axioms Kasumi.Drive.Measurement.product_error
#print axioms Kasumi.Drive.Measurement.product_spec
#print axioms Kasumi.Drive.Measurement.product_zero
