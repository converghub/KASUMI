import ImpactBracketGrid

/-!
Range reduction and an integer numerator for the initial exponential
enclosure. The degree-15 polynomial and its remainder share one denominator.
Only the final two quotients in this stage need directed rounding.
-/
namespace Kasumi.Impact.Bracket

def seriesNum (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (seriesNum a b n + a^n) * b * (n+1)

def seriesDen (b n : ℕ) : ℕ := b^n * n.factorial

theorem seriesDen_pos {b : ℕ} (hb : 0 < b) (n : ℕ) : 0 < seriesDen b n :=
  Nat.mul_pos (pow_pos hb n) (Nat.factorial_pos n)

theorem series_eval (a b n : ℕ) (hb : 0 < b) :
    (seriesNum a b n : ℝ) / seriesDen b n =
      ∑ i ∈ Finset.range n, ((a : ℝ) / b)^i / i.factorial := by
  induction n with
  | zero => simp [seriesNum]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, seriesNum]
    unfold seriesDen
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    have hd : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
    have hf : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    field_simp
    ring

theorem series_one (a b n : ℕ) (hb : 0 < b) (hn : 0 < n) :
    1 ≤ (seriesNum a b n : ℝ) / seriesDen b n := by
  rw [series_eval a b n hb]
  have h : ∀ i ∈ Finset.range n, 0 ≤ ((a : ℝ) / b)^i / i.factorial :=
    fun i _ => by positivity
  simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] using
    Finset.single_le_sum h (Finset.mem_range.mpr hn)

theorem series_tail {z : ℝ} {n : ℕ} (hz : 0 ≤ z) (hn : 0 < n) :
    z^n * (n + 1) / ((n.factorial : ℝ) * n) ≤ 2 * z^n / n.factorial ∧
    2 * z^n / n.factorial ≤ 2 * z^n := by
  have hf : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · rw [mul_comm (n.factorial : ℝ), ← div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
    have h := mul_le_mul_of_nonneg_left (show (n : ℝ) + 1 ≤ 2 * n by linarith)
      (pow_nonneg hz n)
    linarith only [h]
  · exact div_le_self (by positivity) hf

theorem series_bounds (a b n : ℕ) (hb : 0 < b) (hn : 0 < n) (hx : (a : ℝ) / b ≤ 1) :
    (seriesNum a b n : ℝ) / seriesDen b n ≤ Real.exp ((a : ℝ) / b) ∧
    Real.exp ((a : ℝ) / b) ≤ ((seriesNum a b n + 2*a^n : ℕ) : ℝ) / seriesDen b n ∧
    ((seriesNum a b n + 2*a^n : ℕ) : ℝ) / seriesDen b n ≤
      (seriesNum a b n : ℝ) / seriesDen b n + 2 * ((a : ℝ) / b)^n := by
  have hz : 0 ≤ (a : ℝ) / b := by positivity
  have he := Real.exp_bound' hz hx hn
  have ht := series_tail hz hn
  have hu : ((seriesNum a b n + 2*a^n : ℕ) : ℝ) / seriesDen b n =
      (seriesNum a b n : ℝ) / seriesDen b n + 2 * ((a : ℝ) / b)^n / n.factorial := by
    unfold seriesDen
    push_cast
    rw [add_div, div_pow, ← mul_div_assoc, div_div]
  rw [hu, series_eval a b n hb]
  exact ⟨Real.sum_le_exp_of_nonneg hz n, he.trans (add_le_add le_rfl ht.1),
         add_le_add le_rfl ht.2⟩

def levels (p : ℕ) : ℕ := p / 16 + 8

def reducedDen (p : ℕ) (q : ℚ) : ℕ := q.den * scale (levels p)

noncomputable def reduced (p : ℕ) (q : ℚ) : ℝ := |(q : ℝ)| / scale (levels p)

noncomputable def radius (p : ℕ) : ℝ := 200 / (scale (levels p) : ℝ)

def seed (ceiling : Bool) (p : ℕ) (q : ℚ) : ℕ :=
  let a := q.num.natAbs
  let b := reducedDen p q
  let v := seriesNum a b 16 + if ceiling then 2*a^16 else 0
  ratio ceiling p v (seriesDen b 16)

theorem reducedDen_pos (p : ℕ) (q : ℚ) : 0 < reducedDen p q :=
  Nat.mul_pos q.den_pos (scale_pos _)

theorem reduced_eq (p : ℕ) (q : ℚ) : (q.num.natAbs : ℝ) / reducedDen p q = reduced p q := by
  rw [reducedDen, Nat.cast_mul, ← div_div, abs_ratio, reduced]

theorem reduced_le (p : ℕ) {q : ℚ} (h : |q| ≤ 200) : reduced p q ≤ radius p := by
  have hq : |(q : ℝ)| ≤ 200 := by exact_mod_cast h
  exact div_le_div_of_nonneg_right hq (scale_pos_real _).le

theorem radius_le_one (p : ℕ) : radius p ≤ 1 := by
  apply (div_le_one (scale_pos_real _)).mpr
  have hs : scale 8 ≤ scale (levels p) :=
    Nat.pow_le_pow_right (by decide) (by unfold levels; omega)
  exact_mod_cast (show 200 ≤ scale 8 by decide).trans hs

theorem seed_one (p : ℕ) (q : ℚ) : 1 ≤ value p (seed false p q) := by
  simp only [seed, Bool.false_eq_true, ↓reduceIte, add_zero]
  exact one_le_ratio_lower _ _ _ (seriesDen_pos (reducedDen_pos p q) _)
    (series_one _ _ _ (reducedDen_pos p q) (by decide))

theorem seed_spec (p : ℕ) {q : ℚ} (h : |q| ≤ 200) :
    value p (seed false p q) ≤ Real.exp (reduced p q) ∧
    Real.exp (reduced p q) ≤ value p (seed true p q) ∧
    value p (seed true p q) - value p (seed false p q) ≤
      2 * (radius p)^16 + 2 * tick p := by
  let a := q.num.natAbs
  let b := reducedDen p q
  have hb := reducedDen_pos p q
  have hd := seriesDen_pos hb 16
  have hz : (a : ℝ) / b ≤ radius p := (reduced_eq p q).le.trans (reduced_le p h)
  have hs := series_bounds a b 16 hb (by decide) (hz.trans (radius_le_one p))
  have hl := ratio_lower p (seriesNum a b 16) (seriesDen b 16) hd
  have hu := ratio_upper p (seriesNum a b 16 + 2*a^16) (seriesDen b 16) hd
  have ht := pow_le_pow_left₀ (show 0 ≤ (a : ℝ) / b by positivity) hz 16
  rw [← reduced_eq]
  simp only [seed, Bool.false_eq_true, ↓reduceIte, add_zero]
  refine ⟨hl.1.trans hs.1, hs.2.1.trans hu.1, ?_⟩
  change value p (ratio true p (seriesNum a b 16 + 2*a^16) (seriesDen b 16)) -
      value p (ratio false p (seriesNum a b 16) (seriesDen b 16)) ≤ _
  linarith only [hu.2, hl.2, hs.2.2, ht]

end Kasumi.Impact.Bracket
#print axioms Kasumi.Impact.Bracket.seriesDen_pos
#print axioms Kasumi.Impact.Bracket.series_eval
#print axioms Kasumi.Impact.Bracket.series_one
#print axioms Kasumi.Impact.Bracket.series_tail
#print axioms Kasumi.Impact.Bracket.series_bounds
#print axioms Kasumi.Impact.Bracket.reducedDen_pos
#print axioms Kasumi.Impact.Bracket.reduced_eq
#print axioms Kasumi.Impact.Bracket.reduced_le
#print axioms Kasumi.Impact.Bracket.radius_le_one
#print axioms Kasumi.Impact.Bracket.seed_one
#print axioms Kasumi.Impact.Bracket.seed_spec
