import ImpactBracketGrid

/-!
Binary powers of points or intervals in [0,1]. The bound counts the error of
each rounded product including intermediate squarings. It also propagates
the supplied base uncertainty. The exponent itself is ample structural fuel.
Each recursive call halves the exponent and stops at zero or one.
-/
namespace Kasumi.Impact.Bracket

def powBits (ceiling : Bool) (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => scale p
  | k+1, n =>
    if n = 0 then scale p else if n = 1 then a else
      let t := powBits ceiling p a k (n/2)
      let s := times ceiling p t t
      if n % 2 = 0 then s else times ceiling p s a

def baseGrid (ceiling : Bool) (p : ℕ) (q : ℚ) : ℕ :=
  ratio ceiling p q.num.natAbs q.den

def power (p n : ℕ) (A : Box) : Box :=
  endpoints p (powBits false p (baseGrid false p A.lo) n n)
              (powBits true p (baseGrid true p A.hi) n n)

def powAt (p n : ℕ) (q : ℚ) : Box := power p n (point q)

structure PowerBand (p n a b : ℕ) (x cost : ℝ) : Prop where
  lower : value p a ≤ x
  upper : x ≤ value p b
  unit : value p b ≤ 1
  gap : value p b - value p a + 2 * tick p ≤ n * cost

theorem base_band (p : ℕ) {A : Box} {x : ℝ} (hx : Holds A x) (hl : 0 ≤ A.lo)
    (hu : A.hi ≤ 1) :
    PowerBand p 1 (baseGrid false p A.lo) (baseGrid true p A.hi) x
      ((width A : ℝ) + 4 * tick p) := by
  have ha : 0 ≤ (A.lo : ℝ) := Rat.cast_nonneg.mpr hl
  have hb : 0 ≤ (A.hi : ℝ) := ha.trans (hx.1.trans hx.2)
  have hc : (A.hi : ℝ) ≤ 1 := by exact_mod_cast hu
  have h := ratio_lower p A.lo.num.natAbs A.lo.den A.lo.den_pos
  have k := ratio_upper p A.hi.num.natAbs A.hi.den A.hi.den_pos
  rw [abs_ratio, abs_of_nonneg ha] at h
  rw [abs_ratio, abs_of_nonneg hb] at k
  refine ⟨h.1.trans hx.1, hx.2.trans k.1, ?_, ?_⟩
  · apply ratio_upper_le_one _ _ _ A.hi.den_pos
    rw [abs_ratio, abs_of_nonneg hb]
    exact hc
  · rw [Nat.cast_one, one_mul, width, Rat.cast_sub]
    unfold baseGrid
    linarith only [h.2, k.2]

theorem band_mul {p n m a b c d : ℕ} {x y cost : ℝ}
    (hx : PowerBand p n a b x cost) (hy : PowerBand p m c d y cost) :
    PowerBand p (n+m) (times false p a c) (times true p b d) (x*y) cost := by
  have h₀ := (value_nonneg p a).trans hx.lower
  have h₁ := (value_nonneg p c).trans hy.lower
  have h₂ := hx.lower.trans hx.upper
  have h₃ := hy.lower.trans hy.upper
  have h₄ := times_lower p a c
  have h₅ := times_upper p b d
  refine ⟨h₄.1.trans (mul_le_mul hx.lower hy.lower (value_nonneg p c) h₀),
          (mul_le_mul hx.upper hy.upper h₁ (value_nonneg p b)).trans h₅.1,
          times_upper_le_one hx.unit hy.unit, ?_⟩
  have hprod : value p b * value p d - value p a * value p c ≤
      (value p b - value p a) + (value p d - value p c) := by
    calc
      _ = (value p b - value p a) * value p d + value p a * (value p d - value p c) := by ring
      _ ≤ (value p b - value p a) * 1 + 1 * (value p d - value p c) :=
        add_le_add (mul_le_mul_of_nonneg_left hy.unit (sub_nonneg.mpr h₂))
          (mul_le_mul_of_nonneg_right (h₂.trans hx.unit) (sub_nonneg.mpr h₃))
      _ = _ := by rw [one_mul, mul_one]
  rw [Nat.cast_add, add_mul]
  linarith only [hprod, hx.gap, hy.gap, h₄.2, h₅.2]

theorem powBits_band {p a b : ℕ} {x cost : ℝ} (hx : PowerBand p 1 a b x cost)
    (k n : ℕ) (hn : 0 < n) (hk : n < 2^k) :
    PowerBand p n (powBits false p a k n) (powBits true p b k n) (x^n) cost := by
  induction k generalizing n with
  | zero => rw [pow_zero] at hk; omega
  | succ k ih =>
    rw [pow_succ] at hk
    by_cases he : n = 1
    · subst n
      simpa only [powBits, Nat.one_ne_zero, ↓reduceIte, pow_one] using hx
    have h := ih (n/2) (by omega) (by omega)
    have hh := band_mul h h
    have hn' : n ≠ 0 := hn.ne'
    rw [← pow_add] at hh
    by_cases hpar : n % 2 = 0
    · have heq : n/2 + n/2 = n := by omega
      rw [heq] at hh
      simpa only [powBits, hn', he, hpar, ↓reduceIte] using hh
    · have hh' := band_mul hh hx
      have heq : n/2 + n/2 + 1 = n := by omega
      rw [← pow_succ, heq] at hh'
      simpa only [powBits, hn', he, hpar, ↓reduceIte] using hh'

theorem power_spec (p n : ℕ) {A : Box} {x : ℝ} (hx : Holds A x)
    (hl : 0 ≤ A.lo) (hu : A.hi ≤ 1) :
    Holds (power p n A) (x^n) ∧ 0 ≤ (power p n A).lo ∧ (power p n A).hi ≤ 1 ∧
    width (power p n A) ≤ n * (width A + 4 / scale p) := by
  by_cases hn : n = 0
  · subst n
    have hs : 0 < (scale p : ℚ) := Nat.cast_pos.mpr (scale_pos p)
    simp [power, powBits, endpoints, div_self hs.ne', Holds, width]
  have h := powBits_band (base_band p hx hl hu) n n
    (Nat.pos_of_ne_zero hn) Nat.lt_two_pow_self
  refine ⟨endpoints_holds.mpr ⟨h.lower, h.upper⟩, ?_, ?_, ?_⟩
  · simp only [power, endpoints]
    positivity
  · simp only [power, endpoints]
    exact (div_le_one (Nat.cast_pos.mpr (scale_pos p))).mpr
      (Nat.cast_le.mpr ((value_le_one _ _).mp h.unit))
  · apply (Rat.cast_le (K := ℝ)).mp
    rw [power, endpoints_width, Rat.cast_mul, Rat.cast_add, Rat.cast_div,
        Rat.cast_natCast, Rat.cast_natCast, Rat.cast_ofNat]
    have hcost : (4 : ℝ) / scale p = 4 * tick p := by unfold tick; ring
    rw [hcost]
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (tick_pos p).le)) h.gap

theorem power_holds (p n : ℕ) {A : Box} {x : ℝ} (hx : Holds A x)
    (hl : 0 ≤ A.lo) (hu : A.hi ≤ 1) : Holds (power p n A) (x^n) :=
  (power_spec p n hx hl hu).1

theorem power_width (p n : ℕ) {A : Box} {x : ℝ} (hx : Holds A x)
    (hl : 0 ≤ A.lo) (hu : A.hi ≤ 1) :
    width (power p n A) ≤ n * (width A + 4 / scale p) :=
  (power_spec p n hx hl hu).2.2.2

theorem powAt_holds (p n : ℕ) {q : ℚ} (hl : 0 ≤ q) (hu : q ≤ 1) :
    Holds (powAt p n q) ((q : ℝ)^n) := power_holds p n (point_holds q) hl hu

theorem powAt_width (p n : ℕ) {q : ℚ} (hl : 0 ≤ q) (hu : q ≤ 1) :
    width (powAt p n q) ≤ n * (4 / scale p) := by
  have h := power_width p n (point_holds q) hl hu
  simpa only [powAt, width, point, sub_self, zero_add] using h

theorem powAt_55_scaled {p n : ℕ} {q : ℚ} (hp : 4 * n * 10^55 ≤ scale p)
    (hl : 0 ≤ q) (hu : q ≤ 1) : width (powAt p n q) ≤ 1 / 10^55 := by
  apply (powAt_width p n hl hu).trans
  rw [← mul_div_assoc, div_le_div_iff₀ (Nat.cast_pos.mpr (scale_pos p)) (by positivity),
      one_mul, mul_comm (n : ℚ)]
  exact_mod_cast hp

theorem powAt_55 {p n : ℕ} {q : ℚ} (hp : 208 ≤ p) (hn : n ≤ 2000000)
    (hl : 0 ≤ q) (hu : q ≤ 1) : width (powAt p n q) ≤ 1 / 10^55 := by
  have hs : scale 208 ≤ scale p := Nat.pow_le_pow_right (by decide) hp
  have h₁ := Nat.mul_le_mul_right (10^55) (Nat.mul_le_mul_left 4 hn)
  have h₂ : 4 * 2000000 * 10^55 ≤ scale 208 := by decide +kernel
  exact powAt_55_scaled (h₁.trans (h₂.trans hs)) hl hu

end Kasumi.Impact.Bracket
#print axioms Kasumi.Impact.Bracket.base_band
#print axioms Kasumi.Impact.Bracket.band_mul
#print axioms Kasumi.Impact.Bracket.powBits_band
#print axioms Kasumi.Impact.Bracket.power_spec
#print axioms Kasumi.Impact.Bracket.power_holds
#print axioms Kasumi.Impact.Bracket.power_width
#print axioms Kasumi.Impact.Bracket.powAt_holds
#print axioms Kasumi.Impact.Bracket.powAt_width
#print axioms Kasumi.Impact.Bracket.powAt_55_scaled
#print axioms Kasumi.Impact.Bracket.powAt_55
