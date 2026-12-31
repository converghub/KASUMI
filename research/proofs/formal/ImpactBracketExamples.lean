import ImpactBracketPower
import ImpactBracketPrecision

/-!
Decimal witnesses are integer cells. Each displayed cell is checked by
reduction of rational inequalities after the real enclosure theorem.
-/
namespace Kasumi.Impact.Bracket

def decimal (digits : ℕ) (n : ℤ) : Box :=
  ⟨(n : ℚ) / 10^digits, ((n : ℚ) + 1) / 10^digits⟩

theorem decimal_width (digits : ℕ) (n : ℤ) :
    width (decimal digits n) = 1 / 10^digits := by
  simp only [decimal, width, ← sub_div, add_sub_cancel_left]

theorem sample_signed {x y : ℝ} (hx : Holds ⟨-2, 3⟩ x) (hy : Holds ⟨-5, -4⟩ y) :
    Holds ⟨-7, -1⟩ (x+y) ∧ Holds ⟨2, 8⟩ (x-y) ∧ Holds ⟨-15, 10⟩ (x*y) ∧
    Holds ⟨-3/4, 1/2⟩ (x/y) :=
  ⟨widen (add_holds hx hy) (by decide +kernel),
   widen (sub_holds hx hy) (by decide +kernel),
   widen (mul_holds hx hy) (by decide +kernel),
   widen (div_holds hx hy (by decide +kernel)) (by decide +kernel)⟩

theorem sample_rejection :
    div? (point 1) ⟨-1, 1⟩ = none ∧ div? (point 1) ⟨-1, 0⟩ = none ∧
    div? (point 1) ⟨0, 1⟩ = none ∧ div? (point 1) (point 0) = none ∧
    div? (point 1) ⟨2, 4⟩ = some ⟨1/4, 1/2⟩ ∧
    roundOut 2 ⟨-1/3, 1/3⟩ = ⟨-1/2, 1/2⟩ := by decide +kernel

theorem sample_exp_twentieth :
    Holds (decimal 55 10512710963760240396975176363356452201748212960550625287)
      (Real.exp (1/20)) := by
  have h := expAt_holds 576 (q := 1/20) (by decide +kernel)
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h
  exact widen h (by decide +kernel)

theorem sample_exp_large :
    Holds (decimal 55
      7225973768125749258177477042189305697356874428527319284032697891232219093614738916615619265890625705574684020431014294181771106771193682264809)
      (Real.exp 200) := by
  have h := expAt_holds 576 (q := 200) (by decide +kernel)
  rw [Rat.cast_ofNat] at h
  exact widen h (by decide +kernel)

theorem sample_exp_negative :
    Holds (decimal 142 13838965267367375306486814569790846854030475823394772093)
      (Real.exp (-200)) := by
  have h := expAt_holds 576 (q := -200) (by decide +kernel)
  rw [Rat.cast_neg, Rat.cast_ofNat] at h
  exact widen h (by decide +kernel)

theorem sample_exp_tiny :
    Holds (decimal 55 10000000000000000000200000000000000000002000000000000000)
      (Real.exp (2/10^20)) := by
  have h := expAt_holds 576 (q := 2/10^20) (by decide +kernel)
  rw [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_ofNat] at h
  exact widen h (by decide +kernel)

theorem sample_decay :
    Holds (decimal 75 19999999999999999999800000000000000000001333333333333333)
      (1 - Real.exp (-(2/10^20))) := by
  have h := sub_holds (point_holds 1) (expAt_holds 576 (q := -(2/10^20)) (by decide +kernel))
  rw [Rat.cast_one, Rat.cast_neg, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_ofNat] at h
  exact widen h (by decide +kernel)

theorem sample_power :
    Holds (decimal 55 3678795331412834540733332519665216629829259205792444992)
      ((2000000/2000001 : ℝ)^2000000) := by
  have h := powAt_holds 256 2000000 (q := 2000000/2000001)
    (by decide +kernel) (by decide +kernel)
  rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat] at h
  exact widen h (by decide +kernel)

theorem sample_power_long :
    Holds (decimal 55 3678794411714423215936843729556036558378258480259361251)
      ((1 - 1/10^20 : ℝ)^(10^20 : ℕ)) := by
  have h := powAt_holds 256 (10^20) (q := 1 - 1/10^20)
    (by decide +kernel) (by decide +kernel)
  rw [Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] at h
  exact widen h (by decide +kernel)

theorem sample_exp_interval {x : ℝ} (hx : Holds ⟨-1/20, 1/20⟩ x) :
    Holds ⟨95/100, 106/100⟩ (Real.exp x) :=
  widen (expBox_holds 240 hx (by decide +kernel) (by decide +kernel)) (by decide +kernel)

theorem sample_power_interval {x : ℝ} (hx : Holds ⟨2000000/2000001, 2000001/2000002⟩ x) :
    Holds ⟨367879/10^6, 367880/10^6⟩ (x^2000000) :=
  widen (power_holds 208 2000000 hx (by decide +kernel) (by decide +kernel)) (by decide +kernel)

theorem sample_boundaries :
    expAt 576 0 = point 1 ∧ powAt 208 0 0 = point 1 ∧
    powAt 208 2000000 0 = point 0 ∧ powAt 208 2000000 1 = point 1 ∧
    powAt 208 2000000 (1/2) = ⟨0, 1 / 2^208⟩ := by decide +kernel

end Kasumi.Impact.Bracket
#print axioms Kasumi.Impact.Bracket.decimal_width
#print axioms Kasumi.Impact.Bracket.sample_signed
#print axioms Kasumi.Impact.Bracket.sample_rejection
#print axioms Kasumi.Impact.Bracket.sample_exp_twentieth
#print axioms Kasumi.Impact.Bracket.sample_exp_large
#print axioms Kasumi.Impact.Bracket.sample_exp_negative
#print axioms Kasumi.Impact.Bracket.sample_exp_tiny
#print axioms Kasumi.Impact.Bracket.sample_decay
#print axioms Kasumi.Impact.Bracket.sample_power
#print axioms Kasumi.Impact.Bracket.sample_power_long
#print axioms Kasumi.Impact.Bracket.sample_exp_interval
#print axioms Kasumi.Impact.Bracket.sample_power_interval
#print axioms Kasumi.Impact.Bracket.sample_boundaries
