import quad_numeric_series

/-! A dyadic exponential via halving and directed squaring. The precision
can be chosen for a whole interval or for a single rational input. -/

namespace Kasumi.Quadrature.Numeric

noncomputable def spread (d s : ℕ) := (3 * (2:ℝ)^s - 1) * quantum d

/-- The same number of fractional bits is retained through all squarings. -/
def rising (d t : ℕ) : ℕ → ℚ → ℚ
  | 0, r => unitExp r d t
  | s+1, r => down d ((rising d t s (r/2))^2)

theorem spread_step (d s : ℕ) : spread d (s+1) = 2 * spread d s + quantum d := by
  unfold spread
  rw [pow_succ]
  ring

theorem spread_nonneg (d s : ℕ) : 0 ≤ spread d s := by
  induction s with
  | zero =>
    simpa [spread,show (3:ℝ) - 1 = 2 from by norm_num] using
      mul_nonneg (show (0:ℝ) ≤ 2 from zero_le_two) (quantum_pos d).le
  | succ n h =>
    rw [spread_step]
    exact add_nonneg (mul_nonneg zero_le_two h) (quantum_pos d).le

theorem square_error {z : ℝ} {u : ℚ} {d s : ℕ} (hl : 1 ≤ u) (hu : (u:ℝ) ≤ z)
    (h : z - u ≤ spread d s * z) :
    1 ≤ down d (u^2) ∧ (down d (u^2):ℝ) ≤ z^2 ∧
      z^2 - down d (u^2) ≤ spread d (s+1) * z^2 := by
  have h₁ : 1 ≤ (u:ℝ) := by exact_mod_cast hl
  have h₂ : 1 ≤ z := h₁.trans hu
  have hz := zero_le_one.trans h₂
  refine ⟨down_one _ (one_le_pow₀ hl), (down_le _ _).trans ?_, ?_⟩
  · push_cast
    exact pow_le_pow_left₀ (zero_le_one.trans h₁) hu _
  have h₃ : z^2 - (u:ℝ)^2 ≤ 2 * spread d s * z^2 := by
    calc
      _ = (z - u) * (z + u) := by ring
      _ ≤ (spread d s * z) * (2*z) :=
        mul_le_mul h (by linarith) (by linarith) (mul_nonneg (spread_nonneg _ _) hz)
      _ = _ := by ring
  have h₄ := down_error d (u^2)
  push_cast at h₄
  have h₅ := le_mul_of_one_le_right (quantum_pos d).le (one_le_pow₀ (n:=2) h₂)
  rw [spread_step]
  linarith

theorem rising_spec (d t s : ℕ) {r : ℚ} (hr : 0 ≤ r) (hu : r * 2^t ≤ 2^s) :
    1 ≤ rising d t s r ∧ (rising d t s r:ℝ) ≤ Real.exp r ∧
      Real.exp r - rising d t s r ≤ spread d s * Real.exp r := by
  induction s generalizing r with
  | zero =>
    rw [rising, spread, pow_zero, mul_one, show (3:ℝ)-1 = 2 from by norm_num]
    exact unit_spec d t hr ((le_div_iff₀ (by positivity)).mpr (by simpa using hu))
  | succ n ih =>
    rw [pow_succ (2:ℚ) n] at hu
    obtain ⟨hl,hk,hs⟩ := ih (show 0 ≤ r / 2 from by positivity) (by linarith)
    have e : Real.exp (r:ℝ) = Real.exp ((r / 2:ℚ):ℝ)^2 := by
      push_cast
      rw [pow_two, ← Real.exp_add, add_halves]
    rw [rising,e]
    exact square_error hl hk hs

theorem exp_one_cap : Real.exp 1 ≤ 4 := by
  have h := Real.exp_bound' (by norm_num : (0:ℝ) ≤ 1) le_rfl (n:=1) (by decide)
  norm_num at h
  linarith

theorem exp_cap {r : ℚ} {b : ℕ} (hb : r ≤ b) : Real.exp r ≤ 4^b := by
  have h : (r:ℝ) ≤ b := by exact_mod_cast hb
  calc
    _ ≤ Real.exp ((b:ℝ)*1) := Real.exp_le_exp.mpr (by rwa [mul_one])
    _ = Real.exp 1 ^ b := Real.exp_nat_mul 1 b
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le exp_one_cap b

theorem inverse_error {u : ℚ} {z g : ℝ} (hl : 1 ≤ u) (hu : (u:ℝ) ≤ z)
    (h : z - u ≤ g * z) :
    |z⁻¹ - ((u⁻¹:ℚ):ℝ)| ≤ g := by
  have h₁ : (1:ℝ) ≤ u := by exact_mod_cast hl
  have hp : 0 < (u:ℝ) := zero_lt_one.trans_le h₁
  have hz : 0 < z := hp.trans_le hu
  rw [Rat.cast_inv,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (inv_anti₀ hp hu))]
  calc
    _ = (z-u)/z/(u:ℝ) := by field_simp; exact Or.inl (mul_comm _ _)
    _ ≤ (z-u)/z := div_le_self (by exact div_nonneg (sub_nonneg.mpr hu) hz.le) h₁
    _ ≤ _ := (div_le_iff₀ hz).mpr h

def signedExp (d t s : ℕ) (r : ℚ) :=
  if 0 ≤ r then rising d t s r else (rising d t s (-r))⁻¹

theorem signed_error (d t s b : ℕ) {r : ℚ} (hr : |r| * 2^t ≤ 2^s) (hb : r ≤ b) :
    |Real.exp r - signedExp d t s r| ≤ spread d s * 4^b := by
  unfold signedExp
  split
  · rename_i hn
    obtain ⟨_,hu,h⟩ := rising_spec d t s hn (by rwa [abs_of_nonneg hn] at hr)
    rw [abs_of_nonneg (sub_nonneg.mpr hu)]
    exact h.trans (mul_le_mul_of_nonneg_left (exp_cap hb) (spread_nonneg d s))
  · rename_i hn
    obtain ⟨hl,hu,h⟩ := rising_spec d t s (show 0 ≤ -r from neg_nonneg.mpr (le_of_not_ge hn))
      (by rwa [abs_of_neg (lt_of_not_ge hn)] at hr)
    have hh := inverse_error hl hu h
    rw [Rat.cast_neg, Real.exp_neg, inv_inv] at hh
    exact hh.trans (le_mul_of_one_le_right (spread_nonneg d s) (one_le_pow₀ (by norm_num)))

/-- A common precision for |r| ≤ 2^s and r ≤ b. -/
def work (j s b : ℕ) := j+3+s+2*b

theorem work_error (j s b : ℕ) : spread (work j s b) s * 4^b ≤ quantum (j+1) := by
  unfold spread
  calc
    _ ≤ 4 * (2:ℝ)^s * quantum (work j s b) * 4^b := by
      gcongr
      · exact (quantum_pos _).le
      · linarith [show 0 ≤ (2:ℝ)^s from by positivity]
    _ = _ := by
      unfold quantum work
      rw [pow_add, pow_add, pow_add, pow_add, pow_mul]
      norm_num
      field_simp
      ring

/-- A fixed-point array may share the term count n. At each upward
step the square is truncated to the same scale. -/
def squareChain (m z : ℤ) : ℕ → ℤ
  | 0 => z
  | s+1 => (squareChain m z s)^2 / m

def fixedRise (d n s : ℕ) (r : ℚ) :=
  squareChain (2^d) (fixedHorner (2^d) (r/2^s) n 0) s

theorem fixedRise_eq (d t s : ℕ) (r : ℚ) :
    unpack d (fixedRise d (degree d t) s r) = rising d t s r := by
  induction s generalizing r with
  | zero =>
    rw [fixedRise,squareChain,pow_zero,div_one]
    exact unit_fixed d t r
  | succ s ih =>
    rw [fixedRise,squareChain,unpack_square,pow_succ' (2:ℚ) s,←div_div]
    rw [rising,←ih,fixedRise]

def batchExp (s b n : ℕ) (r : ℚ) (j : ℕ) :=
  let d := work j s b
  let z := unpack d (fixedRise d n s |r|)
  down (j+1) (if 0 ≤ r then z else z⁻¹)

theorem batch_eq (m b t : ℕ) (r : ℚ) (j : ℕ) :
    batchExp m b (degree (work j m b) t) r j = down (j+1) (signedExp (work j m b) t m r) := by
  dsimp [batchExp,signedExp]
  rw [fixedRise_eq]
  split
  · rename_i h
    rw [abs_of_nonneg h]
  · rename_i h
    rw [abs_of_neg (lt_of_not_ge h)]

theorem batch_spec {s b : ℕ} {r : ℚ} (j t : ℕ) (hr : |r| ≤ 2^s) (hb : r ≤ b) :
    |Real.exp r - batchExp (s+t) b (degree (work j (s+t) b) t) r j| ≤ 1 / (2:ℝ)^j := by
  have h : |r| * 2^t ≤ 2^(s+t) := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right hr (by positivity)
  rw [batch_eq]
  exact down_half j ((signed_error _ t (s+t) b h hb).trans (work_error _ _ _))

def intervalExp (s b : ℕ) (r : ℚ) (j : ℕ) :=
  batchExp s b (degree (work j s b) 0) r j

theorem interval_eq (s b : ℕ) (r : ℚ) (j : ℕ) :
    intervalExp s b r j = down (j+1) (signedExp (work j s b) 0 s r) :=
  batch_eq s b 0 r j

theorem interval_spec {s b : ℕ} {r : ℚ} (j : ℕ) (hr : |r| ≤ 2^s) (hb : r ≤ b) :
    |Real.exp r - intervalExp s b r j| ≤ 1 / (2:ℝ)^j :=
  batch_spec j 0 hr hb

/-- Least number of halvings needed for a radius. -/
def halves (n : ℕ) := if n ≤ 1 then 0 else (n-1).log2 + 1

theorem halves_iff (n s : ℕ) : halves n ≤ s ↔ n ≤ 2^s := by
  unfold halves
  split
  · rename_i he
    exact iff_of_true (Nat.zero_le _) (he.trans (Nat.one_le_pow _ _ (by decide)))
  · rename_i he
    rw [Nat.succ_le_iff, Nat.log2_lt (by omega)]
    omega

theorem halves_cap (r : ℚ) : |r| ≤ 2^halves ⌈|r|⌉₊ := by
  refine (Nat.le_ceil |r|).trans ?_
  exact_mod_cast (halves_iff _ _).mp (le_refl (halves ⌈|r|⌉₊))

theorem cutoff {r : ℚ} {j : ℕ} (h : r ≤ -(j:ℚ)) :
    Real.exp r ≤ 1 / (2:ℝ)^j := by
  have hu : (r:ℝ) ≤ -(j:ℝ) := by exact_mod_cast h
  have h₁ : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    _ ≤ Real.exp (-(j*1:ℝ)) := Real.exp_le_exp.mpr (by rwa [mul_one])
    _ = 1 / Real.exp 1 ^ j := by rw [Real.exp_neg,Real.exp_nat_mul,one_div]
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ zero_le_two h₁ _)

/-- Absolute tolerance 2^(-j) for all signed rational arguments.
Very negative inputs require no Taylor evaluation. -/
def exponential (r : ℚ) (j : ℕ) : ℚ :=
  if r = 0 then 1 else
  if r ≤ -(j:ℚ) then 0 else intervalExp (halves ⌈|r|⌉₊) ⌈r⌉₊ r j

theorem exponential_spec (r : ℚ) (j : ℕ) :
    |Real.exp (r:ℝ) - (exponential r j:ℝ)| ≤ 1 / (2:ℝ)^j := by
  unfold exponential
  split
  · rename_i h
    rw [h,Rat.cast_zero,Real.exp_zero,Rat.cast_one,sub_self,abs_zero]
    positivity
  split
  · rename_i h
    rw [Rat.cast_zero,sub_zero,abs_of_pos (Real.exp_pos _)]
    exact cutoff h
  exact interval_spec j (halves_cap r) (Nat.le_ceil _)

theorem exponential_zero (j : ℕ) : exponential 0 j = 1 := by simp [exponential]

end Kasumi.Quadrature.Numeric

#print axioms Kasumi.Quadrature.Numeric.spread_step
#print axioms Kasumi.Quadrature.Numeric.spread_nonneg
#print axioms Kasumi.Quadrature.Numeric.square_error
#print axioms Kasumi.Quadrature.Numeric.rising_spec
#print axioms Kasumi.Quadrature.Numeric.exp_one_cap
#print axioms Kasumi.Quadrature.Numeric.exp_cap
#print axioms Kasumi.Quadrature.Numeric.inverse_error
#print axioms Kasumi.Quadrature.Numeric.signed_error
#print axioms Kasumi.Quadrature.Numeric.work_error
#print axioms Kasumi.Quadrature.Numeric.fixedRise_eq
#print axioms Kasumi.Quadrature.Numeric.batch_eq
#print axioms Kasumi.Quadrature.Numeric.batch_spec
#print axioms Kasumi.Quadrature.Numeric.interval_eq
#print axioms Kasumi.Quadrature.Numeric.interval_spec
#print axioms Kasumi.Quadrature.Numeric.halves_iff
#print axioms Kasumi.Quadrature.Numeric.halves_cap
#print axioms Kasumi.Quadrature.Numeric.cutoff
#print axioms Kasumi.Quadrature.Numeric.exponential_spec
#print axioms Kasumi.Quadrature.Numeric.exponential_zero
