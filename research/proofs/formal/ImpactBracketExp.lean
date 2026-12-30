import ImpactBracketSeries

/-!
The initial interval for exp(|q| / 2^levels) is squared on a dyadic grid.
Negative arguments use the exact reciprocal of a strictly positive interval.
The input range is checked separately from the precision parameter.
-/
namespace Kasumi.Impact.Bracket

def squareN (ceiling : Bool) (p : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | k+1, a => squareN ceiling p k (times ceiling p a a)

theorem squareN_one {p a : ℕ} (k : ℕ) (ha : 1 ≤ value p a) :
    1 ≤ value p (squareN false p k a) := by
  induction k generalizing a with
  | zero => exact ha
  | succ k ih => exact ih (one_le_times_lower ha ha)

theorem squareN_spec {p a b : ℕ} {z : ℝ} (k : ℕ) (ha : value p a ≤ Real.exp z)
    (hb : Real.exp z ≤ value p b) :
    value p (squareN false p k a) ≤ Real.exp ((scale k : ℝ) * z) ∧
    Real.exp ((scale k : ℝ) * z) ≤ value p (squareN true p k b) := by
  induction k generalizing a b z with
  | zero => simpa only [scale, pow_zero, Nat.cast_one, one_mul, squareN] using And.intro ha hb
  | succ k ih =>
    have h := (Real.exp_pos z).le
    have hl : value p (times false p a a) ≤ Real.exp (z+z) := by
      rw [Real.exp_add]
      exact (times_lower p a a).1.trans (mul_le_mul ha ha (value_nonneg p a) h)
    have hu : Real.exp (z+z) ≤ value p (times true p b b) := by
      rw [Real.exp_add]
      exact (mul_le_mul hb hb h (value_nonneg p b)).trans (times_upper p b b).1
    have he : (scale (k+1) : ℝ) * z = (scale k : ℝ) * (z+z) := by
      rw [scale, scale, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [he]
    exact ih hl hu

def expAbs (p : ℕ) (q : ℚ) : Box :=
  endpoints p (squareN false p (levels p) (seed false p q))
              (squareN true p (levels p) (seed true p q))

theorem expAbs_one (p : ℕ) (q : ℚ) : 1 ≤ (expAbs p q).lo := by
  apply (Rat.cast_le (K := ℝ)).mp
  simp only [expAbs, endpoints, Rat.cast_one, Rat.cast_div, Rat.cast_natCast]
  exact squareN_one _ (seed_one p q)

theorem expAbs_away (p : ℕ) (q : ℚ) : Away (expAbs p q) :=
  Or.inl (zero_lt_one.trans_le (expAbs_one p q))

theorem expAbs_holds (p : ℕ) {q : ℚ} (h : |q| ≤ 200) :
    Holds (expAbs p q) (Real.exp |(q : ℝ)|) := by
  have hs := seed_spec p h
  have hv := squareN_spec (levels p) hs.1 hs.2.1
  rw [reduced, mul_div_cancel₀ _ (scale_pos_real _).ne'] at hv
  exact endpoints_holds.mpr hv

def expAt (p : ℕ) (q : ℚ) : Box :=
  if q < 0 then inv (expAbs p q) (expAbs_away p q) else expAbs p q

def expBox (p : ℕ) (A : Box) : Box := ⟨(expAt p A.lo).lo, (expAt p A.hi).hi⟩

theorem expAt_holds (p : ℕ) {q : ℚ} (h : |q| ≤ 200) :
    Holds (expAt p q) (Real.exp q) := by
  have hs := expAbs_holds p h
  unfold expAt
  split
  · rename_i hn
    have hi := inv_holds hs (expAbs_away p q)
    have hn' : (q : ℝ) < 0 := by exact_mod_cast hn
    rwa [abs_of_neg hn', Real.exp_neg, inv_inv] at hi
  · rename_i hn
    rwa [abs_of_nonneg (Rat.cast_nonneg.mpr (le_of_not_gt hn))] at hs

theorem expAt_pos (p : ℕ) {q : ℚ} (h : |q| ≤ 200) : 0 < (expAt p q).lo := by
  have hl : 0 < (expAbs p q).lo := zero_lt_one.trans_le (expAbs_one p q)
  have hs := expAbs_holds p h
  unfold expAt
  split
  · exact inv_pos.mpr (hl.trans_le (Rat.cast_le.mp (hs.1.trans hs.2)))
  · exact hl

theorem expBox_holds (p : ℕ) {A : Box} {x : ℝ} (hx : Holds A x)
    (hl : -200 ≤ A.lo) (hu : A.hi ≤ 200) : Holds (expBox p A) (Real.exp x) := by
  have ho := Rat.cast_le.mp (hx.1.trans hx.2)
  have h₁ := expAt_holds p (abs_le.mpr ⟨hl, ho.trans hu⟩)
  have h₂ := expAt_holds p (abs_le.mpr ⟨hl.trans ho, hu⟩)
  exact ⟨h₁.1.trans (Real.exp_le_exp.mpr hx.1), (Real.exp_le_exp.mpr hx.2).trans h₂.2⟩

end Kasumi.Impact.Bracket
#print axioms Kasumi.Impact.Bracket.squareN_one
#print axioms Kasumi.Impact.Bracket.squareN_spec
#print axioms Kasumi.Impact.Bracket.expAbs_one
#print axioms Kasumi.Impact.Bracket.expAbs_away
#print axioms Kasumi.Impact.Bracket.expAbs_holds
#print axioms Kasumi.Impact.Bracket.expAt_holds
#print axioms Kasumi.Impact.Bracket.expAt_pos
#print axioms Kasumi.Impact.Bracket.expBox_holds
