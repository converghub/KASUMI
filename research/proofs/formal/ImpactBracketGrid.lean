import ImpactBracket

/-!
Directed integer division on a nonnegative dyadic grid. The two local error
inequalities are in the same real units as the quantity being enclosed.
-/
namespace Kasumi.Impact.Bracket

def directed (ceiling : Bool) (a b : ℕ) : ℕ :=
  if ceiling then (a + b - 1) / b else a / b

def ratio (ceiling : Bool) (p a b : ℕ) : ℕ := directed ceiling (a * scale p) b

def times (ceiling : Bool) (p a b : ℕ) : ℕ := directed ceiling (a * b) (scale p)

noncomputable def value (p a : ℕ) : ℝ := (a : ℝ) / scale p

noncomputable def tick (p : ℕ) : ℝ := 1 / (scale p : ℝ)

def endpoints (p a b : ℕ) : Box := ⟨(a : ℚ) / scale p, (b : ℚ) / scale p⟩

theorem endpoints_holds {p a b : ℕ} {x : ℝ} :
    Holds (endpoints p a b) x ↔ value p a ≤ x ∧ x ≤ value p b := by
  simp only [Holds, endpoints, value, Rat.cast_div, Rat.cast_natCast]

theorem endpoints_width (p a b : ℕ) :
    (width (endpoints p a b) : ℝ) = value p b - value p a := by
  simp only [width, endpoints, value, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast]

theorem abs_ratio (q : ℚ) : (q.num.natAbs : ℝ) / q.den = |(q : ℝ)| := by
  rw [Rat.cast_def, abs_div, Int.cast_natAbs, Int.cast_abs, abs_of_nonneg (show (0 : ℝ) ≤ q.den from Nat.cast_nonneg q.den)]

theorem scale_pos_real (p : ℕ) : 0 < (scale p : ℝ) := Nat.cast_pos.mpr (scale_pos p)

theorem tick_pos (p : ℕ) : 0 < tick p := one_div_pos.mpr (scale_pos_real p)

theorem value_nonneg (p a : ℕ) : 0 ≤ value p a :=
  div_nonneg (Nat.cast_nonneg _) (scale_pos_real p).le

theorem value_scale (p : ℕ) : value p (scale p) = 1 := div_self (scale_pos_real p).ne'

theorem value_le_one (p a : ℕ) : value p a ≤ 1 ↔ a ≤ scale p :=
  (div_le_one (scale_pos_real p)).trans Nat.cast_le

theorem one_le_value (p a : ℕ) : 1 ≤ value p a ↔ scale p ≤ a :=
  (one_le_div (scale_pos_real p)).trans Nat.cast_le

theorem directed_lower (a b : ℕ) (hb : 0 < b) :
    (directed false a b : ℝ) ≤ (a : ℝ) / b ∧
    (a : ℝ) / b ≤ (directed false a b : ℝ) + 1 := by
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  change ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b ∧ (a : ℝ) / b ≤ ((a / b : ℕ) : ℝ) + 1
  rw [le_div_iff₀ hb', div_le_iff₀ hb']
  have h := (Nat.lt_mul_div_succ a hb).le
  rw [mul_comm] at h
  exact ⟨by exact_mod_cast Nat.div_mul_le_self a b, by exact_mod_cast h⟩

theorem directed_upper (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / b ≤ (directed true a b : ℝ) ∧
    (directed true a b : ℝ) ≤ (a : ℝ) / b + 1 := by
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  let k := (a + b - 1) / b
  change (a : ℝ) / b ≤ k ∧ (k : ℝ) ≤ (a : ℝ) / b + 1
  constructor
  · apply (div_le_iff₀ hb').mpr
    have h : a + b - 1 < b * (k + 1) := Nat.lt_mul_div_succ _ hb
    rw [mul_add, mul_one, mul_comm b k] at h
    exact_mod_cast (show a ≤ k * b by omega)
  · rw [← sub_le_iff_le_add, le_div_iff₀ hb', sub_mul, one_mul, sub_le_iff_le_add]
    exact_mod_cast (Nat.div_mul_le_self (a + b - 1) b).trans (Nat.sub_le _ _)

theorem grid_lower (p a b : ℕ) (hb : 0 < b) :
    value p (directed false a b) ≤ (a : ℝ) / b / scale p ∧
    (a : ℝ) / b / scale p ≤ value p (directed false a b) + tick p := by
  have h := directed_lower a b hb
  unfold value tick
  rw [← add_div]
  exact ⟨div_le_div_of_nonneg_right h.1 (scale_pos_real p).le,
         div_le_div_of_nonneg_right h.2 (scale_pos_real p).le⟩

theorem grid_upper (p a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / b / scale p ≤ value p (directed true a b) ∧
    value p (directed true a b) ≤ (a : ℝ) / b / scale p + tick p := by
  have h := directed_upper a b hb
  unfold value tick
  rw [← add_div]
  exact ⟨div_le_div_of_nonneg_right h.1 (scale_pos_real p).le,
         div_le_div_of_nonneg_right h.2 (scale_pos_real p).le⟩

theorem ratio_lower (p a b : ℕ) (hb : 0 < b) :
    value p (ratio false p a b) ≤ (a : ℝ) / b ∧
    (a : ℝ) / b ≤ value p (ratio false p a b) + tick p := by
  have h := grid_lower p (a * scale p) b hb
  rw [Nat.cast_mul, mul_div_right_comm, mul_div_cancel_right₀ _ (scale_pos_real p).ne'] at h
  exact h

theorem ratio_upper (p a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / b ≤ value p (ratio true p a b) ∧
    value p (ratio true p a b) ≤ (a : ℝ) / b + tick p := by
  have h := grid_upper p (a * scale p) b hb
  rw [Nat.cast_mul, mul_div_right_comm, mul_div_cancel_right₀ _ (scale_pos_real p).ne'] at h
  exact h

theorem times_lower (p a b : ℕ) :
    value p (times false p a b) ≤ value p a * value p b ∧
    value p a * value p b ≤ value p (times false p a b) + tick p := by
  have h := grid_lower p (a * b) (scale p) (scale_pos p)
  rw [Nat.cast_mul, div_div, mul_div_mul_comm] at h
  exact h

theorem times_upper (p a b : ℕ) :
    value p a * value p b ≤ value p (times true p a b) ∧
    value p (times true p a b) ≤ value p a * value p b + tick p := by
  have h := grid_upper p (a * b) (scale p) (scale_pos p)
  rw [Nat.cast_mul, div_div, mul_div_mul_comm] at h
  exact h

theorem ratio_upper_le_one (p a b : ℕ) (hb : 0 < b) (h : (a : ℝ) / b ≤ 1) :
    value p (ratio true p a b) ≤ 1 := by
  have hab := Nat.cast_le.mp ((div_le_one (Nat.cast_pos.mpr hb)).mp h)
  have hm : a * scale p ≤ scale p * b := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ hab
  apply (value_le_one _ _).mpr
  exact (Nat.div_le_iff_le_mul hb).mpr (Nat.sub_le_sub_right (Nat.add_le_add_right hm b) 1)

theorem one_le_ratio_lower (p a b : ℕ) (hb : 0 < b) (h : 1 ≤ (a : ℝ) / b) :
    1 ≤ value p (ratio false p a b) := by
  have hba := Nat.cast_le.mp ((one_le_div (Nat.cast_pos.mpr hb)).mp h)
  apply (one_le_value _ _).mpr
  apply (Nat.le_div_iff_mul_le hb).mpr
  rw [mul_comm]
  exact Nat.mul_le_mul_right _ hba

theorem times_upper_le_one {p a b : ℕ} (ha : value p a ≤ 1) (hb : value p b ≤ 1) :
    value p (times true p a b) ≤ 1 := by
  have hm := Nat.mul_le_mul ((value_le_one _ _).mp ha) ((value_le_one _ _).mp hb)
  apply (value_le_one _ _).mpr
  exact (Nat.div_le_iff_le_mul (scale_pos p)).mpr
    (Nat.sub_le_sub_right (Nat.add_le_add_right hm _) 1)

theorem one_le_times_lower {p a b : ℕ} (ha : 1 ≤ value p a) (hb : 1 ≤ value p b) :
    1 ≤ value p (times false p a b) := by
  have hm := Nat.mul_le_mul ((one_le_value _ _).mp ha) ((one_le_value _ _).mp hb)
  exact (one_le_value _ _).mpr ((Nat.le_div_iff_mul_le (scale_pos p)).mpr hm)

end Kasumi.Impact.Bracket
#print axioms Kasumi.Impact.Bracket.endpoints_holds
#print axioms Kasumi.Impact.Bracket.endpoints_width
#print axioms Kasumi.Impact.Bracket.abs_ratio
#print axioms Kasumi.Impact.Bracket.scale_pos_real
#print axioms Kasumi.Impact.Bracket.tick_pos
#print axioms Kasumi.Impact.Bracket.value_nonneg
#print axioms Kasumi.Impact.Bracket.value_scale
#print axioms Kasumi.Impact.Bracket.value_le_one
#print axioms Kasumi.Impact.Bracket.one_le_value
#print axioms Kasumi.Impact.Bracket.directed_lower
#print axioms Kasumi.Impact.Bracket.directed_upper
#print axioms Kasumi.Impact.Bracket.grid_lower
#print axioms Kasumi.Impact.Bracket.grid_upper
#print axioms Kasumi.Impact.Bracket.ratio_lower
#print axioms Kasumi.Impact.Bracket.ratio_upper
#print axioms Kasumi.Impact.Bracket.times_lower
#print axioms Kasumi.Impact.Bracket.times_upper
#print axioms Kasumi.Impact.Bracket.ratio_upper_le_one
#print axioms Kasumi.Impact.Bracket.one_le_ratio_lower
#print axioms Kasumi.Impact.Bracket.times_upper_le_one
#print axioms Kasumi.Impact.Bracket.one_le_times_lower
