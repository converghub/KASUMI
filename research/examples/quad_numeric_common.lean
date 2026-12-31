import Mathlib.Data.Complex.Exponential

/-! Dyadic rounding in the finite point evaluator. -/

namespace Kasumi.Quadrature.Numeric

noncomputable def quantum (d : ℕ) : ℝ := 1 / (2:ℝ)^d

/-- Floor on a dyadic mesh. Negative arguments use the same directed rounding. -/
def down (d : ℕ) (r : ℚ) : ℚ := (⌊r * 2^d⌋ : ℤ) / (2:ℚ)^d

theorem quantum_pos (d : ℕ) : 0 < quantum d := by
  unfold quantum
  positivity

theorem quantum_succ (d : ℕ) : quantum (d+1) + quantum (d+1) = quantum d := by
  unfold quantum
  rw [pow_succ]
  field_simp
  ring

theorem quantum_order {d e : ℕ} (h : d ≤ e) : quantum e ≤ quantum d := by
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h)

theorem down_one {r : ℚ} (d : ℕ) (hr : 1 ≤ r) : 1 ≤ down d r := by
  have h : (((2:ℤ)^d:ℤ):ℚ) ≤ r * 2^d := by
    push_cast
    exact le_mul_of_one_le_left (by positivity) hr
  have u : (2:ℤ)^d ≤ ⌊r * 2^d⌋ := Int.le_floor.mpr h
  rw [down, le_div_iff₀ (by positivity), one_mul]
  exact_mod_cast u

theorem down_le (d : ℕ) (r : ℚ) : (down d r:ℝ) ≤ r := by
  have h : down d r ≤ r := by
    rw [down, div_le_iff₀ (by positivity)]
    exact Int.floor_le _
  exact_mod_cast h

theorem down_error (d : ℕ) (r : ℚ) : (r:ℝ) - down d r < quantum d := by
  have h : r - down d r < 1 / (2:ℚ)^d := by
    rw [sub_lt_iff_lt_add', down, ← add_div, lt_div_iff₀ (by positivity)]
    exact Int.lt_floor_add_one _
  have u := (Rat.cast_lt (K:=ℝ)).mpr h
  push_cast at u
  exact u

theorem down_spec (d : ℕ) (r : ℚ) : |(r:ℝ) - down d r| ≤ quantum d := by
  rw [abs_of_nonneg (sub_nonneg.mpr (down_le d r))]
  exact (down_error d r).le

theorem down_half (d : ℕ) {x : ℝ} {r : ℚ} (h : |x - r| ≤ quantum (d+1)) :
    |x - down (d+1) r| ≤ 1 / (2:ℝ)^d := by
  exact (abs_sub_le _ _ _).trans <|
    (add_le_add h (down_spec (d+1) r)).trans_eq (quantum_succ d)

/-- Interpret a signed fixed-point integer with d fractional bits. -/
def unpack (d : ℕ) (z : ℤ) : ℚ := (z:ℚ) / 2^d

theorem unpack_zero (d : ℕ) : unpack d 0 = 0 := by simp [unpack]

theorem unpack_square (d : ℕ) (z : ℤ) :
    unpack d (z^2 / (2:ℤ)^d) = down d ((unpack d z)^2) := by
  have h : (unpack d z)^2 * 2^d = ((z^2:ℤ):ℚ)/((2^d:ℕ):ℚ) := by
    unfold unpack
    push_cast
    field_simp
    ring
  rw [down,h,Rat.floor_intCast_div_natCast]
  push_cast
  rfl

end Kasumi.Quadrature.Numeric

#print axioms Kasumi.Quadrature.Numeric.quantum_pos
#print axioms Kasumi.Quadrature.Numeric.quantum_succ
#print axioms Kasumi.Quadrature.Numeric.quantum_order
#print axioms Kasumi.Quadrature.Numeric.down_one
#print axioms Kasumi.Quadrature.Numeric.down_le
#print axioms Kasumi.Quadrature.Numeric.down_error
#print axioms Kasumi.Quadrature.Numeric.down_spec
#print axioms Kasumi.Quadrature.Numeric.down_half
#print axioms Kasumi.Quadrature.Numeric.unpack_zero
#print axioms Kasumi.Quadrature.Numeric.unpack_square
