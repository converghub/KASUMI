import ImpactBracketExp

/-!
Uniform precision of both signs of the exponential. The error recurrence is
relative to the computed lower endpoint, which is at least one throughout the
positive squarings. Reciprocation preserves this relative enclosure exactly.
-/
namespace Kasumi.Impact.Bracket

theorem times_relative {p a b : ℕ} {t : ℝ} (ha : 1 ≤ value p a)
    (ht : 5 * tick p ≤ t) (ht' : t ≤ 1) (hc : value p b ≤ (1 + t) * value p a) :
    value p (times true p b b) ≤ (1 + 4*t) * value p (times false p a a) := by
  have ht₀ : 0 ≤ t := (mul_nonneg (by norm_num) (tick_pos p).le).trans ht
  have h₁ := times_lower p a a
  have h₂ := times_upper p b b
  have h₃ := one_le_times_lower ha ha
  have hsq : value p b * value p b ≤ (1 + 3*t) * (value p a * value p a) := by
    calc
      _ ≤ ((1 + t) * value p a) * ((1 + t) * value p a) :=
        mul_le_mul hc hc (value_nonneg _ _) ((value_nonneg _ _).trans hc)
      _ = ((1 + t) * (1 + t)) * (value p a * value p a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith)
        (mul_nonneg (value_nonneg _ _) (value_nonneg _ _))
  have hround : (1 + 3*t) * tick p + tick p ≤ t * value p (times false p a a) := by
    calc
      _ ≤ 4 * tick p + tick p :=
        add_le_add (mul_le_mul_of_nonneg_right (by linarith) (tick_pos p).le) le_rfl
      _ ≤ t * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h₃ ht₀
  calc
    _ ≤ value p b * value p b + tick p := h₂.2
    _ ≤ (1 + 3*t) * (value p a * value p a) + tick p := add_le_add hsq le_rfl
    _ ≤ (1 + 3*t) * (value p (times false p a a) + tick p) + tick p :=
      add_le_add (mul_le_mul_of_nonneg_left h₁.2 (by positivity)) le_rfl
    _ ≤ _ := by linarith only [hround]

theorem squareN_relative {p a b : ℕ} {t : ℝ} (k : ℕ) (ha : 1 ≤ value p a)
    (ht : 5 * tick p ≤ t) (ht' : 4^k * t ≤ 1) (hc : value p b ≤ (1 + t) * value p a) :
    value p (squareN true p k b) ≤ (1 + 4^k * t) * value p (squareN false p k a) := by
  induction k generalizing a b t with
  | zero => simpa only [pow_zero, one_mul, squareN] using hc
  | succ k ih =>
    have ht₀ : 0 ≤ t := (mul_nonneg (by norm_num) (tick_pos p).le).trans ht
    have ht₁ : t ≤ 1 :=
      (le_mul_of_one_le_left ht₀ (one_le_pow₀ (by norm_num))).trans ht'
    rw [pow_succ, mul_assoc] at ht' ⊢
    exact ih (one_le_times_lower ha ha) (by linarith only [ht, ht₀]) ht'
      (times_relative ha ht ht₁ hc)

def initialError (p : ℕ) : ℚ :=
  2 * (200 / (scale (levels p) : ℚ))^16 + 8 * (1 / (scale p : ℚ))

def expBudget (p : ℕ) : ℚ := 4^(levels p) * initialError p

theorem expBudget_nonneg (p : ℕ) : 0 ≤ expBudget p := by
  unfold expBudget initialError
  positivity

theorem initialError_eq (p : ℕ) :
    (initialError p : ℝ) = 2 * (radius p)^16 + 8 * tick p := by
  simp only [initialError, radius, tick, Rat.cast_add, Rat.cast_mul, Rat.cast_div,
    Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one]

theorem seed_relative (p : ℕ) {q : ℚ} (h : |q| ≤ 200) :
    5 * tick p ≤ (initialError p : ℝ) ∧
    value p (seed true p q) ≤ (1 + (initialError p : ℝ)) * value p (seed false p q) := by
  have hl := seed_one p q
  have hs := (seed_spec p h).2.2
  have he := initialError_eq p
  have ht := tick_pos p
  have hr : 0 ≤ (radius p)^16 := by positivity
  have hn : 0 ≤ (initialError p : ℝ) := by linarith only [he, ht, hr]
  have hw := le_mul_of_one_le_right hn hl
  exact ⟨by linarith only [ht, hr, he], by linarith only [hs, hw, he, ht]⟩

theorem expAbs_relative {p : ℕ} {q : ℚ} (h : |q| ≤ 200) (hb : expBudget p ≤ 1) :
    (expAbs p q).hi ≤ (1 + expBudget p) * (expAbs p q).lo := by
  have hs := seed_relative p h
  have he : (4 : ℝ)^(levels p) * initialError p ≤ 1 := by
    unfold expBudget at hb
    exact_mod_cast hb
  apply (Rat.cast_le (K := ℝ)).mp
  simp only [expAbs, endpoints, expBudget, Rat.cast_add, Rat.cast_mul, Rat.cast_one,
    Rat.cast_pow, Rat.cast_ofNat, Rat.cast_div, Rat.cast_natCast]
  exact squareN_relative _ (seed_one p q) hs.1 he hs.2

theorem expAt_relative {p : ℕ} {q : ℚ} (h : |q| ≤ 200) (hb : expBudget p ≤ 1) :
    (expAt p q).hi ≤ (1 + expBudget p) * (expAt p q).lo := by
  have hr := expAbs_relative h hb
  unfold expAt
  split
  · have hs := expAbs_holds p h
    have hl : 0 < (expAbs p q).lo := zero_lt_one.trans_le (expAbs_one p q)
    have hu := hl.trans_le (Rat.cast_le.mp (hs.1.trans hs.2))
    change (expAbs p q).lo⁻¹ ≤ (1 + expBudget p) * (expAbs p q).hi⁻¹
    rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hl hu, one_mul]
    exact hr
  · exact hr

theorem expAt_relative_width {p : ℕ} {q : ℚ} (h : |q| ≤ 200) (hb : expBudget p ≤ 1) :
    width (expAt p q) ≤ expBudget p * (expAt p q).lo := by
  unfold width
  linarith only [expAt_relative h hb]

theorem exp_200_bound : Real.exp 200 ≤ ((11 : ℝ) / 4)^200 := by
  have h := Real.exp_bound' (x := 1) (by norm_num) le_rfl (n := 3) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have h₁ : Real.exp 1 ≤ 11 / 4 := by linarith
  have h₂ := Real.exp_nat_mul 1 200
  rw [Nat.cast_ofNat, mul_one] at h₂
  rw [h₂]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h₁ _

theorem expAt_width {p : ℕ} {q : ℚ} (h : |q| ≤ 200) (hb : expBudget p ≤ 1) :
    width (expAt p q) ≤ expBudget p * (11 / 4)^200 := by
  have hu : (q : ℝ) ≤ 200 := by exact_mod_cast (abs_le.mp h).2
  have hl := (expAt_holds p h).1.trans ((Real.exp_le_exp.mpr hu).trans exp_200_bound)
  have hl' : (expAt p q).lo ≤ (11 / 4)^200 := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]
    exact hl
  exact (expAt_relative_width h hb).trans
    (mul_le_mul_of_nonneg_left hl' (expBudget_nonneg p))

theorem radius_compare (l j : ℕ) :
    (4 : ℚ)^j * (200 / (scale (l+j) : ℚ))^16 ≤ (200 / (scale l : ℚ))^16 := by
  have hd : 0 < (scale j : ℚ) := Nat.cast_pos.mpr (scale_pos j)
  have h₁ : 1 ≤ (scale j : ℚ) := by exact_mod_cast scale_pos j
  have he : (4 : ℚ)^j = (scale j : ℚ)^2 := by
    rw [scale, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hb := he.le.trans (pow_le_pow_right₀ h₁ (show 2 ≤ 16 by decide))
  have hden : scale (l+j) = scale l * scale j := pow_add _ _ _
  rw [hden, Nat.cast_mul, ← div_div, div_pow, ← mul_div_assoc]
  apply (div_le_iff₀ (pow_pos hd 16)).mpr
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem tick_compare {p m j : ℕ} (h : m + 2*j ≤ p) :
    (4 : ℚ)^j * (1 / (scale p : ℚ)) ≤ 1 / (scale m : ℚ) := by
  have hs : scale m * 4^j ≤ scale p := by
    calc
      _ = scale (m + 2*j) := by unfold scale; rw [pow_add, pow_mul]; rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) h
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (Nat.cast_pos.mpr (scale_pos p))
    (Nat.cast_pos.mpr (scale_pos m)), one_mul, mul_comm]
  exact_mod_cast hs

theorem expBudget_compare {p m : ℕ} (hp : m ≤ p) (hm : m % 16 = 0) :
    expBudget p ≤ expBudget m := by
  let j := levels p - levels m
  have he : levels p = levels m + j := by unfold j levels; omega
  have hq : m + 2*j ≤ p := by unfold j levels; omega
  unfold expBudget initialError
  rw [he, pow_add, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_add, mul_left_comm ((4 : ℚ)^j) 2, mul_left_comm ((4 : ℚ)^j) 8]
  exact add_le_add (mul_le_mul_of_nonneg_left (radius_compare (levels m) j) (by norm_num))
    (mul_le_mul_of_nonneg_left (tick_compare hq) (by norm_num))

theorem expBudget_55 {p : ℕ} (hp : 240 ≤ p) : expBudget p ≤ 1 / 10^55 :=
  (expBudget_compare hp (by decide)).trans (by decide +kernel)

theorem expAt_relative_55 {p : ℕ} {q : ℚ} (hp : 240 ≤ p) (h : |q| ≤ 200) :
    width (expAt p q) ≤ (1 / 10^55) * (expAt p q).lo :=
  (expAt_relative_width h ((expBudget_55 hp).trans (by decide +kernel))).trans
    (mul_le_mul_of_nonneg_right (expBudget_55 hp) (expAt_pos p h).le)

theorem expAt_55 {p : ℕ} {q : ℚ} (hp : 576 ≤ p) (h : |q| ≤ 200) :
    width (expAt p q) ≤ 1 / 10^55 := by
  have hb := expBudget_compare hp (by decide)
  exact (expAt_width h (hb.trans (by decide +kernel))).trans
    ((mul_le_mul_of_nonneg_right hb (by positivity)).trans (by decide +kernel))

theorem expBox_width (p : ℕ) {A : Box} {x : ℝ} (hx : Holds A x)
    (hl : -200 ≤ A.lo) (hu : A.hi ≤ 200) :
    width (expBox p A) ≤ (expBox p A).hi * width A +
      (width (expAt p A.lo) + width (expAt p A.hi)) := by
  have ho := Rat.cast_le.mp (hx.1.trans hx.2)
  have h₁ := expAt_holds p (abs_le.mpr ⟨hl, ho.trans hu⟩)
  have h₂ := expAt_holds p (abs_le.mpr ⟨hl.trans ho, hu⟩)
  have h₃ := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp ((A.lo : ℝ) - A.hi)) (Real.exp_pos (A.hi : ℝ)).le
  rw [Real.exp_sub, mul_div_cancel₀ _ (Real.exp_pos _).ne'] at h₃
  have h₄ := mul_le_mul_of_nonneg_right h₂.2 (sub_nonneg.mpr (hx.1.trans hx.2))
  apply (Rat.cast_le (K := ℝ)).mp
  simp only [width, expBox, Rat.cast_add, Rat.cast_mul, Rat.cast_sub]
  linarith only [h₁.2, h₂.1, h₃, h₄]

theorem expBox_55 {p : ℕ} {A : Box} {x : ℝ} (hp : 576 ≤ p) (hx : Holds A x)
    (hl : -200 ≤ A.lo) (hu : A.hi ≤ 200) :
    width (expBox p A) ≤ (expBox p A).hi * width A + 2 / 10^55 := by
  have ho := Rat.cast_le.mp (hx.1.trans hx.2)
  have h₁ := expAt_55 hp (abs_le.mpr ⟨hl, ho.trans hu⟩)
  have h₂ := expAt_55 hp (abs_le.mpr ⟨hl.trans ho, hu⟩)
  exact (expBox_width p hx hl hu).trans <|
    add_le_add le_rfl ((add_le_add h₁ h₂).trans (by decide +kernel))

end Kasumi.Impact.Bracket
#print axioms Kasumi.Impact.Bracket.times_relative
#print axioms Kasumi.Impact.Bracket.squareN_relative
#print axioms Kasumi.Impact.Bracket.expBudget_nonneg
#print axioms Kasumi.Impact.Bracket.initialError_eq
#print axioms Kasumi.Impact.Bracket.seed_relative
#print axioms Kasumi.Impact.Bracket.expAbs_relative
#print axioms Kasumi.Impact.Bracket.expAt_relative
#print axioms Kasumi.Impact.Bracket.expAt_relative_width
#print axioms Kasumi.Impact.Bracket.exp_200_bound
#print axioms Kasumi.Impact.Bracket.expAt_width
#print axioms Kasumi.Impact.Bracket.radius_compare
#print axioms Kasumi.Impact.Bracket.tick_compare
#print axioms Kasumi.Impact.Bracket.expBudget_compare
#print axioms Kasumi.Impact.Bracket.expBudget_55
#print axioms Kasumi.Impact.Bracket.expAt_relative_55
#print axioms Kasumi.Impact.Bracket.expAt_55
#print axioms Kasumi.Impact.Bracket.expBox_width
#print axioms Kasumi.Impact.Bracket.expBox_55
