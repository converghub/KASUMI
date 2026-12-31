import quad_numeric_common

/-! Finite selection of the Taylor degree and a directed Horner rule for the exponential. -/

namespace Kasumi.Quadrature.Numeric

open Finset

/-- A check for the uniform Taylor tail on [0, 2^(-t)], using d bits. -/
def sufficient (d t n : ℕ) := (n+1)*2^d ≤ 2^(t*n)*(n.factorial*n)

def seek (d t : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, k, _ => k
  | fuel+1, k, f =>
    if (k+1)*2^d ≤ 2^(t*k)*(f*k) then k else seek d t fuel (k+1) ((k+1)*f)

/-- Number of terms. The last included exponent is one less. -/
def degree (d t : ℕ) := seek d t (d+1) 1 1

theorem factorial_bound (d : ℕ) : 2^d ≤ (d+1).factorial := by
  induction d with
  | zero => decide
  | succ d h =>
    rw [pow_succ', Nat.factorial_succ (d+1)]
    exact Nat.mul_le_mul (by omega) h

theorem sufficient_cap (d t : ℕ) : sufficient d t (d+2) := by
  unfold sufficient
  calc
    _ ≤ (2*(d+2))*2^d := Nat.mul_le_mul_right _ (by omega)
    _ = 2^(d+1)*(d+2) := by rw [pow_succ]; ring
    _ ≤ (d+2).factorial*(d+2) := Nat.mul_le_mul_right _ (factorial_bound (d+1))
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)

theorem seek_spec (d t fuel k : ℕ) (h : sufficient d t (k+fuel)) :
    k ≤ seek d t fuel k k.factorial ∧ seek d t fuel k k.factorial ≤ k + fuel ∧
      sufficient d t (seek d t fuel k k.factorial) := by
  induction fuel generalizing k with
  | zero => exact ⟨le_rfl, le_rfl, h⟩
  | succ n ih =>
    rw [seek]
    split
    · exact ⟨le_rfl, Nat.le_add_right _ _, by assumption⟩
    · rw [← Nat.factorial_succ]
      rw [show k+n.succ = (k+1)+n by omega] at h ⊢
      obtain ⟨lo, hi, valid⟩ := ih _ h
      exact ⟨(Nat.le_succ k).trans lo, hi, valid⟩

theorem degree_spec (d t : ℕ) :
    0 < degree d t ∧ degree d t ≤ d+2 ∧ sufficient d t (degree d t) := by
  have h := sufficient_cap d t
  rw [show d+2 = 1+(d+1) by omega] at h ⊢
  exact seek_spec d t (d+1) 1 h

theorem seek_le (d t fuel k n : ℕ) (hk : k ≤ n) (h : sufficient d t n) :
    seek d t fuel k k.factorial ≤ n := by
  induction fuel generalizing k with
  | zero => exact hk
  | succ m ih =>
    rw [seek]
    split
    · exact hk
    · rename_i hf
      have hne : k ≠ n := by
        rintro rfl
        exact hf h
      rw [← Nat.factorial_succ]
      exact ih _ (by omega)

theorem degree_le {d t n : ℕ} (hn : 0 < n) (h : sufficient d t n) : degree d t ≤ n :=
  seek_le d t (d+1) 1 n hn h

theorem unit_tail (d t : ℕ) {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1/2^t) :
    Real.exp x - Real.expNear (degree d t) x 0 ≤ quantum d := by
  obtain ⟨hp, _, hs⟩ := degree_spec d t
  have hc : |x| ≤ 1/2^t := by rwa [abs_of_nonneg hl]
  have hb := hc.trans (div_le_self zero_le_one (one_le_pow₀ (by norm_num)))
  have h := Real.exp_bound hb hp
  rw [Real.expNear,mul_zero,add_zero]
  refine (le_abs_self _).trans (h.trans ?_)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hc _) (by positivity)).trans ?_
  rw [div_pow,one_pow,←pow_mul,div_mul_div_comm,one_mul,quantum,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  unfold sufficient at hs
  exact_mod_cast hs

/-- Round down inside the recursion to keep denominators bounded. -/
def horner (d : ℕ) (r : ℚ) : ℕ → ℚ → ℚ
  | 0, y => y
  | k+1, y => horner d r k (down d (1+r/(k+1)*y))

theorem horner_one (d : ℕ) {r : ℚ} (hr : 0 ≤ r) (n : ℕ) {y : ℚ}
    (hy : 0 ≤ y) (hh : n = 0 → 1 ≤ y) : 1 ≤ horner d r n y := by
  induction n generalizing y with
  | zero => exact hh rfl
  | succ k ih =>
    have h : 1 ≤ down d (1+r/(k+1)*y) := down_one _ (le_add_of_nonneg_right (by positivity))
    exact ih (zero_le_one.trans h) (fun _ => h)

theorem horner_bounds (d : ℕ) {r : ℚ} (hr : 0 ≤ r) (n : ℕ) (y : ℚ) :
    0 ≤ Real.expNear n r y - horner d r n y ∧
    Real.expNear n r y - horner d r n y ≤
      (∑ i ∈ range n, (r:ℝ)^i/i.factorial)*quantum d := by
  have hr' : 0 ≤ (r:ℝ) := Rat.cast_nonneg.mpr hr
  induction n generalizing y with
  | zero => simp [horner, Real.expNear_zero]
  | succ k ih =>
    let u : ℚ := 1 + r/(k+1)*y
    have du : (u:ℝ) = 1+(r:ℝ)/(k+1)*y := by
      unfold u
      push_cast
      rfl
    rw [Real.expNear_succ,← du,horner,Finset.sum_range_succ,add_mul]
    change 0 ≤ Real.expNear k r u - horner d r k (down d u) ∧ _
    have e : Real.expNear k r u - horner d r k (down d u) =
        Real.expNear k r (down d u) - horner d r k (down d u) +
        (r:ℝ)^k/k.factorial*((u:ℝ)-down d u) := by
      rw [← Real.expNear_sub]
      ring
    rw [e]
    obtain ⟨lo,hi⟩ := ih (down d u)
    have h : 0 ≤ (r:ℝ)^k/k.factorial := by positivity
    exact ⟨add_nonneg lo (mul_nonneg h (sub_nonneg.mpr (down_le _ _))),
      add_le_add hi (mul_le_mul_of_nonneg_left (down_error _ _).le h)⟩

def unitExp (r : ℚ) (d t : ℕ) := horner d r (degree d t) 0

theorem unit_spec (d t : ℕ) {r : ℚ} (hr : 0 ≤ r) (hu : r ≤ 1/2^t) :
    1 ≤ unitExp r d t ∧ (unitExp r d t:ℝ) ≤ Real.exp r ∧
    Real.exp r - unitExp r d t ≤ 2 * quantum d * Real.exp r := by
  have hp : 1 ≤ unitExp r d t :=
    horner_one d hr (degree d t) le_rfl fun h => ((degree_spec d t).1.ne' h).elim
  have hr' := Rat.cast_nonneg (K:=ℝ) |>.mpr hr
  have hu' := (Rat.cast_le (K:=ℝ)).mpr hu
  push_cast at hu'
  obtain ⟨lo,hi⟩ := horner_bounds d hr (degree d t) 0
  have hs := Real.sum_le_exp_of_nonneg hr' (degree d t)
  have he : Real.expNear (degree d t) r 0 ≤ Real.exp r := by
    rw [Real.expNear,mul_zero,add_zero]
    exact hs
  have lt := unit_tail d t hr' hu'
  have hi' := hi.trans (mul_le_mul_of_nonneg_right hs (quantum_pos d).le)
  have hn := le_mul_of_one_le_right (quantum_pos d).le (Real.one_le_exp_iff.mpr hr')
  simp only [Rat.cast_zero] at lo hi'
  exact ⟨hp,(sub_nonneg.mp lo).trans he,by unfold unitExp; linarith⟩

/-- Each Horner step uses integer arithmetic with exactly one quotient. -/
def fixedHorner (m : ℤ) (r : ℚ) : ℕ → ℤ → ℤ
  | 0, z => z
  | k+1, z => fixedHorner m r k (m + r.num*z / ((r.den*(k+1):ℕ):ℤ))

theorem fixed_step (d k : ℕ) (r : ℚ) (z : ℤ) :
    unpack d ((2:ℤ)^d + r.num*z / ((r.den*(k+1):ℕ):ℤ)) =
      down d (1 + r/(k+1)*unpack d z) := by
  have he : (1 + r/(k+1)*unpack d z)*2^d =
      (((2:ℤ)^d:ℤ):ℚ) + ((r.num*z:ℤ):ℚ) / ((r.den*(k+1):ℕ):ℚ) := by
    unfold unpack
    push_cast
    have h : (r.den:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    conv_lhs => rw [← Rat.num_div_den r]
    field_simp
    ring
  rw [down, he, Int.floor_intCast_add, Rat.floor_intCast_div_natCast]
  rfl

theorem fixed_eq (d : ℕ) (r : ℚ) (k : ℕ) (z : ℤ) :
    unpack d (fixedHorner (2^d) r k z) = horner d r k (unpack d z) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => rw [fixedHorner,ih,fixed_step,horner]

theorem unit_fixed (d t : ℕ) (r : ℚ) :
    unpack d (fixedHorner (2^d) r (degree d t) 0) = unitExp r d t := by
  rw [fixed_eq,unpack_zero,unitExp]

end Kasumi.Quadrature.Numeric

#print axioms Kasumi.Quadrature.Numeric.factorial_bound
#print axioms Kasumi.Quadrature.Numeric.sufficient_cap
#print axioms Kasumi.Quadrature.Numeric.seek_spec
#print axioms Kasumi.Quadrature.Numeric.degree_spec
#print axioms Kasumi.Quadrature.Numeric.seek_le
#print axioms Kasumi.Quadrature.Numeric.degree_le
#print axioms Kasumi.Quadrature.Numeric.unit_tail
#print axioms Kasumi.Quadrature.Numeric.horner_one
#print axioms Kasumi.Quadrature.Numeric.horner_bounds
#print axioms Kasumi.Quadrature.Numeric.unit_spec
#print axioms Kasumi.Quadrature.Numeric.fixed_step
#print axioms Kasumi.Quadrature.Numeric.fixed_eq
#print axioms Kasumi.Quadrature.Numeric.unit_fixed
