import ImpactQuadraticDual

/-! Integer arithmetic for exact signs of a + b √d. No square-free hypothesis is needed. -/
namespace Kasumi.Impact.Envelope.Radical

structure Pair where
  a : ℤ
  b : ℤ

noncomputable def lift (d : ℕ) (x : Pair) : ℝ := x.a + x.b * Real.sqrt d

def whole (n : ℤ) : Pair := ⟨n, 0⟩
def add (x y : Pair) : Pair := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : Pair) : Pair := ⟨x.a - y.a, x.b - y.b⟩
def neg (x : Pair) : Pair := ⟨-x.a, -x.b⟩
def mul (d : ℕ) (x y : Pair) : Pair :=
  ⟨x.a * y.a + x.b * y.b * d, x.a * y.b + x.b * y.a⟩

/-- Compare squares only when the two terms have opposite signs. -/
def nonneg (d : ℕ) (x : Pair) : Bool :=
  if 0 ≤ x.a then
    if 0 ≤ x.b then true else decide (x.b * x.b * d ≤ x.a * x.a)
  else
    if 0 ≤ x.b then decide (x.a * x.a ≤ x.b * x.b * d) else false

def pos (d : ℕ) (x : Pair) : Bool := !(nonneg d (neg x))
def zero (d : ℕ) (x : Pair) : Bool := nonneg d x && nonneg d (neg x)

theorem lift_whole (d : ℕ) (n : ℤ) : lift d (whole n) = n := by
  simp [lift, whole]

theorem lift_add (d : ℕ) (x y : Pair) : lift d (add x y) = lift d x + lift d y := by
  simp only [lift, add, Int.cast_add]
  ring

theorem lift_sub (d : ℕ) (x y : Pair) : lift d (sub x y) = lift d x - lift d y := by
  simp only [lift, sub, Int.cast_sub]
  ring

theorem lift_neg (d : ℕ) (x : Pair) : lift d (neg x) = -lift d x := by
  simp only [lift, neg, Int.cast_neg]
  ring

theorem lift_mul (d : ℕ) (x y : Pair) : lift d (mul d x y) = lift d x * lift d y := by
  simp only [lift, mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  linear_combination -(x.b : ℝ) * y.b * Real.sq_sqrt (Nat.cast_nonneg d)

theorem nonneg_iff (d : ℕ) (x : Pair) : nonneg d x = true ↔ 0 ≤ lift d x := by
  have hd := Real.sqrt_nonneg (d : ℝ)
  have hs := Real.sq_sqrt (Nat.cast_nonneg d)
  unfold nonneg lift
  split
  next ha =>
    have ha' : 0 ≤ (x.a : ℝ) := by exact_mod_cast ha
    split
    next hb =>
      exact iff_of_true rfl (add_nonneg ha' (mul_nonneg (by exact_mod_cast hb) hd))
    next hb =>
      have hb' : (x.b : ℝ) ≤ 0 := by exact_mod_cast (lt_of_not_ge hb).le
      have hn := neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hb' hd)
      rw [decide_eq_true_eq, ← neg_le_iff_add_nonneg, ← sq_le_sq₀ hn ha', neg_sq,
        mul_pow, hs, sq, sq]
      norm_cast
  next ha =>
    have ha' : (x.a : ℝ) < 0 := by exact_mod_cast lt_of_not_ge ha
    split
    next hb =>
      have hb' : 0 ≤ (x.b : ℝ) := by exact_mod_cast hb
      rw [decide_eq_true_eq, ← neg_le_iff_add_nonneg',
        ← sq_le_sq₀ (neg_nonneg.mpr ha'.le) (mul_nonneg hb' hd), neg_sq, mul_pow, hs, sq, sq]
      norm_cast
    next hb =>
      have hb' : (x.b : ℝ) ≤ 0 := by exact_mod_cast (lt_of_not_ge hb).le
      exact iff_of_false Bool.false_ne_true (not_le.mpr
        (add_neg_of_neg_of_nonpos ha' (mul_nonpos_of_nonpos_of_nonneg hb' hd)))

theorem pos_iff (d : ℕ) (x : Pair) : pos d x = true ↔ 0 < lift d x := by
  rw [pos, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, nonneg_iff, lift_neg, neg_nonneg, not_le]

theorem zero_iff (d : ℕ) (x : Pair) : zero d x = true ↔ lift d x = 0 := by
  rw [zero, Bool.and_eq_true, nonneg_iff, nonneg_iff, lift_neg, neg_nonneg, and_comm,
    ← le_antisymm_iff]

end Kasumi.Impact.Envelope.Radical
#print axioms Kasumi.Impact.Envelope.Radical.lift_whole
#print axioms Kasumi.Impact.Envelope.Radical.lift_add
#print axioms Kasumi.Impact.Envelope.Radical.lift_sub
#print axioms Kasumi.Impact.Envelope.Radical.lift_neg
#print axioms Kasumi.Impact.Envelope.Radical.lift_mul
#print axioms Kasumi.Impact.Envelope.Radical.nonneg_iff
#print axioms Kasumi.Impact.Envelope.Radical.pos_iff
#print axioms Kasumi.Impact.Envelope.Radical.zero_iff
