import CaseForceEval

/-! Strict and midpoint rounding criteria for finite binary64 arithmetic.
The format below identifies the two zeros as the same real number.
No rule for exceptional operations is required in the certified region. -/
noncomputable section
namespace Kasumi.CaseForce.Binary64

/-- The finite values, including the subnormal range. -/
def FiniteValue (x : ℝ) : Prop :=
  ∃ m e : ℤ, |m| < 2^53 ∧ -1074 ≤ e ∧ e ≤ 971 ∧ x = m * (2:ℝ)^e

/-- The representable output `y` is strictly closer to `x` than any other finite value. -/
def StrictRN (x y : ℝ) : Prop :=
  FiniteValue y ∧ ∀ z : ℝ, FiniteValue z → z ≠ y → |x-y| < |x-z|

/-- The parity of the normalized significand, with the minimum exponent
allowed to carry the subnormal values and zero. -/
def EvenValue (x : ℝ) : Prop :=
  ∃ m e : ℤ, Even m ∧ |m| < 2^53 ∧ -1074 ≤ e ∧ e ≤ 971 ∧
    (2^52 ≤ |m| ∨ e = -1074) ∧ x = m * (2:ℝ)^e

def Nearest (x y : ℝ) : Prop :=
  FiniteValue y ∧ ∀ z : ℝ, FiniteValue z → |x-y| ≤ |x-z|

/-- Among nearest values, prefer the even significand if there is a tie. -/
def RoundEven (x y : ℝ) : Prop :=
  Nearest x y ∧ ∀ z : ℝ, Nearest x z → z ≠ y → EvenValue y ∧ ¬EvenValue z

/-- A witnessed tie, recording both nearest numbers and the even choice. -/
def Tie (x y t : ℝ) : Prop :=
  t ≠ y ∧ (∀ z, Nearest x z ↔ z = y ∨ z = t) ∧ EvenValue y ∧ ¬EvenValue t

theorem strict_nearest {x y : ℝ} (h : StrictRN x y) : RoundEven x y := by
  refine ⟨⟨h.1, fun z hz => ?_⟩, fun z hz hne => ?_⟩
  · by_cases heq : z = y
    · rw [heq]
    exact (h.2 z hz heq).le
  · exact ((not_lt.mpr (hz.2 y h.1)) (h.2 z hz.1 hne)).elim

theorem tie_even {x y t : ℝ} (h : Tie x y t) : RoundEven x y := by
  refine ⟨(h.2.1 y).mpr (.inl rfl), fun z hz hne => ?_⟩
  have heq := ((h.2.1 z).mp hz).resolve_left hne
  exact heq.symm ▸ h.2.2

theorem round_unique {x y z : ℝ} (h : RoundEven x y) (k : RoundEven x z) : z = y := by
  by_contra hne
  exact (h.2 z k.1 hne).2 (k.2 y h.1 (Ne.symm hne)).1

theorem representable_exact {y : ℝ} (h : FiniteValue y) : StrictRN y y := by
  refine ⟨h, fun z _ hz => ?_⟩
  rw [sub_self, abs_zero]
  exact abs_sub_pos.mpr (Ne.symm hz)

/-- At or beyond the start of a normal binade, all finite values lie on
the grid determined by its least-significant bit. -/
theorem significand_shift {z : ℝ} {n : ℕ} {m e : ℤ} (hm : |m| < 2^53)
    (h : z = m * (2:ℝ)^e) (large : (2:ℝ)^52 ≤ |z| * 2^n) :
    z * 2^n = ((m * 2^(e+(n:ℤ)).toNat : ℤ) : ℝ) := by
  subst z
  have shift : (m:ℝ) * (2:ℝ)^e * 2^n = m * (2:ℝ)^(e+(n:ℤ)) := by
    rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast,mul_assoc]
  have he : 0 ≤ e + (n:ℤ) := by
    by_contra! neg
    have hs := zpow_le_zpow_right₀ (show (1:ℝ) ≤ 2 by norm_num)
      (show e + (n:ℤ) ≤ -1 by omega)
    have hm' : |(m:ℝ)| < 2^53 := by exact_mod_cast hm
    have lt : |(m:ℝ)| * 2^(e+(n:ℤ)) < (2:ℝ)^52 := by
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs (abs_nonneg _))
      norm_num
      linarith
    have pos : 0 < (2:ℝ)^(e+(n:ℤ)) := by positivity
    rw [←abs_of_pos (show 0 < (2:ℝ)^n by positivity), ←abs_mul,shift,
        abs_mul,abs_of_pos pos] at large
    exact (not_lt.mpr large) lt
  rw [shift, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      ← zpow_natCast, Int.toNat_of_nonneg he]

theorem grid_aligned {z : ℝ} {n : ℕ} (hz : FiniteValue z)
    (large : (2:ℝ)^52 ≤ |z| * 2^n) :
    ∃ m : ℤ, z * 2^n = m := by
  obtain ⟨_,_,hm,_,_,h⟩ := hz
  exact ⟨_,significand_shift hm h large⟩

theorem grid_even {z : ℝ} {n : ℕ} (hz : EvenValue z)
    (large : (2:ℝ)^52 ≤ |z| * 2^n) :
    ∃ m : ℤ, z * 2^n = m ∧ Even m := by
  obtain ⟨_,_,he,hm,_,_,_,h⟩ := hz
  exact ⟨_,significand_shift hm h large,he.mul_right _⟩

/-- A competing value at least as close as the proposed answer must differ
from it by at least a whole grid step. -/
theorem competing_gap {x y z : ℝ} {n : ℕ}
    (aligned : ∃ m : ℤ, y * 2^n = m)
    (safe : (2:ℝ)^52 + |x-y| * 2^n ≤ |x| * 2^n)
    (hz : FiniteValue z) (hne : z ≠ y) (compete : |x-z| ≤ |x-y|) :
    1 ≤ |z-y| * 2^n := by
  have pos : 0 < (2:ℝ)^n := by positivity
  have comp := mul_le_mul_of_nonneg_right compete pos.le
  have hs : (2:ℝ)^52 ≤ |z| * 2^n := by
    have ht := mul_le_mul_of_nonneg_right (abs_sub_le x z 0) pos.le
    rw [sub_zero, sub_zero] at ht
    linarith only [ht,comp,safe]
  obtain ⟨b,hb⟩ := grid_aligned hz hs
  obtain ⟨a,ha⟩ := aligned
  by_contra! hsmall
  rw [←abs_of_pos pos,←abs_mul,sub_mul,hb,ha] at hsmall
  have h : |b - a| < (1:ℤ) := by exact_mod_cast hsmall
  have ba : b = a := by
    obtain ⟨hl,hu⟩ := abs_lt.mp h
    omega
  apply hne
  exact mul_right_cancel₀ pos.ne' (hb.trans (ba ▸ ha.symm : (b:ℝ) = y * 2^n))

theorem competing_distance {x y z : ℝ} {n : ℕ}
    (aligned : ∃ m : ℤ, y * 2^n = m)
    (safe : (2:ℝ)^52 + |x-y| * 2^n ≤ |x| * 2^n)
    (hz : FiniteValue z) (hne : z ≠ y) (compete : |x-z| ≤ |x-y|) :
    1 ≤ (|x-z| + |x-y|) * 2^n := by
  apply le_trans (competing_gap aligned safe hz hne compete)
  have ht := abs_sub_le z x y
  rw [abs_sub_comm z x] at ht
  exact mul_le_mul_of_nonneg_right ht (by positivity)

/-- Both distances are in units of `2⁻ⁿ`. No tie-breaking assumption. -/
theorem nearest_grid {x y : ℝ} {n : ℕ} (hy : FiniteValue y)
    (aligned : ∃ m : ℤ, y * 2^n = m)
    (safe : (2:ℝ)^52 + |x-y| * 2^n ≤ |x| * 2^n)
    (close : 2 * |x-y| * 2^n < 1) : StrictRN x y := by
  refine ⟨hy, fun z hz hne => ?_⟩
  by_contra! compete
  have gap := competing_distance aligned safe hz hne compete
  have comp := mul_le_mul_of_nonneg_right compete (show 0 ≤ (2:ℝ)^n by positivity)
  linarith only [gap,comp,close]

theorem nearest_closed {x y : ℝ} {n : ℕ} (hy : FiniteValue y)
    (aligned : ∃ m : ℤ, y * 2^n = m)
    (safe : (2:ℝ)^52 + |x-y| * 2^n ≤ |x| * 2^n)
    (close : 2 * |x-y| * 2^n ≤ 1) : Nearest x y := by
  refine ⟨hy, fun z hz => ?_⟩
  by_contra! compete
  have hne : z ≠ y := by intro h; rw [h] at compete; exact lt_irrefl _ compete
  have gap := competing_distance aligned safe hz hne compete.le
  have comp := mul_lt_mul_of_pos_right compete (show 0 < (2:ℝ)^n by positivity)
  linarith only [gap,comp,close]

theorem midpoint_tie {x y t : ℝ} (h : Nearest x y) (ht : FiniteValue t)
    (he : EvenValue y) (ho : ¬EvenValue t) (mid : t = 2*x-y) : Tie x y t := by
  refine ⟨fun ht' => ho (ht'.symm ▸ he), fun z => ?_, he, ho⟩
  constructor
  · intro hz
    have eq := le_antisymm (hz.2 y h.1) (h.2 z hz.1)
    rcases abs_eq_abs.mp eq with a|a
    · left
      linarith
    · right
      linarith
  · rintro (rfl|rfl)
    · exact h
    refine ⟨ht, fun a ha => ?_⟩
    rw [show x-z = -(x-y) by linarith only [mid],abs_neg]
    exact h.2 a ha

end Kasumi.CaseForce.Binary64

#print axioms Kasumi.CaseForce.Binary64.representable_exact
#print axioms Kasumi.CaseForce.Binary64.strict_nearest
#print axioms Kasumi.CaseForce.Binary64.tie_even
#print axioms Kasumi.CaseForce.Binary64.round_unique
#print axioms Kasumi.CaseForce.Binary64.significand_shift
#print axioms Kasumi.CaseForce.Binary64.grid_aligned
#print axioms Kasumi.CaseForce.Binary64.grid_even
#print axioms Kasumi.CaseForce.Binary64.competing_gap
#print axioms Kasumi.CaseForce.Binary64.competing_distance
#print axioms Kasumi.CaseForce.Binary64.nearest_closed
#print axioms Kasumi.CaseForce.Binary64.midpoint_tie
#print axioms Kasumi.CaseForce.Binary64.nearest_grid
