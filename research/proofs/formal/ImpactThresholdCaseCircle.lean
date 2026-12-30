import ImpactThresholdCase
import Mathlib.Data.Real.Irrational

/-! For every rational setting with a feasible hot branch, both heat limits are irrational.
Clearing denominators turns the circle of radius √57 into an elementary descent modulo three. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Thermometer
open Quadratic Set

theorem rational_table (i : Bool) : readOver rationals (A i) := by
  cases i <;> simp [readOver,A,ofNat_mem,rationals.zero_mem,rationals.one_mem]

theorem rational_rows (h : ℚ) (i : Side Bool) :
    rowOver rationals (sensor 1 1 0 0 h A i) := by
  rcases i with i|(_|_)
  · exact rows_over rationals.one_mem rationals.one_mem rationals.zero_mem rational_table (.inl i)
  · simp [sensor,threshold,rowOver,rationals.zero_mem,rationals.one_mem]
  simp [sensor,threshold,rowOver,rationals.zero_mem,rationals.one_mem,rationals.neg_mem ((rational_iff).mpr ⟨h,rfl⟩)]

theorem square_three (x : ℤ) : 3 ∣ x ∨ x^2 % 3 = 1 := by
  rw [Int.dvd_iff_emod_eq_zero,sq,Int.mul_emod]
  have he : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases he with h|h|h <;> norm_num [h]

theorem integer_circle (n : ℕ) (hn : 0 < n) (x y : ℤ) :
    x^2 + y^2 ≠ 57*(n : ℤ)^2 := by
  induction n using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    intro he
    have hd : 3 ∣ x ∧ 3 ∣ y := by
      rcases square_three x with ⟨a,rfl⟩|hx <;> rcases square_three y with ⟨b,rfl⟩|hy
      · exact ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩
      · rw [mul_pow] at he
        norm_num at he
        omega
      · rw [mul_pow] at he
        norm_num at he
        omega
      omega
    obtain ⟨⟨a,rfl⟩,b,rfl⟩ := hd
    have hd' : 3*(a^2+b^2) = 19*(n : ℤ)^2 := by
      rw [mul_pow,mul_pow] at he
      norm_num at he
      omega
    have hm : 3 ∣ n := by
      rcases square_three n with h|h
      · exact_mod_cast h
      omega
    obtain ⟨m,rfl⟩ := hm
    apply ih m (by omega) (by omega) a b
    push_cast at hd'
    rw [mul_pow] at hd'
    norm_num at hd'
    omega

theorem rational_circle (x y : ℚ) : (x : ℝ)^2 + (y : ℝ)^2 ≠ 57 := by
  intro he
  have hx : 0 < (x.den : ℝ) := by exact_mod_cast x.den_pos
  have hy : 0 < (y.den : ℝ) := by exact_mod_cast y.den_pos
  rw [Rat.cast_def,Rat.cast_def] at he
  field_simp at he
  apply integer_circle (x.den*y.den) (Nat.mul_pos x.den_pos y.den_pos)
    (x.num*y.den) (y.num*x.den)
  have h : ((x.num:ℝ)*y.den)^2 + ((y.num:ℝ)*x.den)^2 = 57*((x.den:ℝ)*y.den)^2 := by
    linear_combination he
  exact_mod_cast h

theorem root_irrational (h : ℚ) (hd : 0 ≤ delta h) : Irrational (Real.sqrt (delta h)) := by
  rintro ⟨x,hx⟩
  apply rational_circle (2*h+1) (2*x)
  push_cast
  rw [hx]
  have hs := Real.sq_sqrt hd
  unfold delta at hs ⊢
  linear_combination 4 * hs

theorem critical_irrational : Irrational critical := by
  rintro ⟨h,he⟩
  have hd : delta h = 0 := by rw [he,delta_factor,sub_self,zero_mul]
  have hi := root_irrational h hd.ge
  rw [hd,Real.sqrt_zero] at hi
  exact hi ⟨0,by norm_num⟩

theorem heat_irrational (h : ℚ) (hh : 3 ≤ (h:ℝ)) (hc : (h:ℝ) < critical) :
    Irrational (36+3*(h:ℝ)/2-3*Real.sqrt (delta h)) ∧
    Irrational (36+3*(h:ℝ)/2+3*Real.sqrt (delta h)) := by
  have hi := (root_irrational h ((delta_pos hh).mpr hc).le).ratCast_mul
    (by norm_num : (3:ℚ) ≠ 0)
  have hs := And.intro (hi.ratCast_sub (36+3*h/2)) (hi.ratCast_add (36+3*h/2))
  push_cast at hs
  exact hs

theorem energy_irrational (h : ℚ) (hh : 3 ≤ (h:ℝ)) (hc : (h:ℝ) < critical) :
    Irrational (28-3*(h:ℝ)/2-3*Real.sqrt (delta h)) ∧
    Irrational (28-3*(h:ℝ)/2+3*Real.sqrt (delta h)) := by
  have hi := (root_irrational h ((delta_pos hh).mpr hc).le).ratCast_mul
    (by norm_num : (3:ℚ) ≠ 0)
  have hs := And.intro (hi.ratCast_sub (28-3*h/2)) (hi.ratCast_add (28-3*h/2))
  push_cast at hs
  exact hs

end Kasumi.Impact.Envelope.Thermometer
#print axioms Kasumi.Impact.Envelope.Thermometer.rational_table
#print axioms Kasumi.Impact.Envelope.Thermometer.rational_rows
#print axioms Kasumi.Impact.Envelope.Thermometer.square_three
#print axioms Kasumi.Impact.Envelope.Thermometer.integer_circle
#print axioms Kasumi.Impact.Envelope.Thermometer.rational_circle
#print axioms Kasumi.Impact.Envelope.Thermometer.root_irrational
#print axioms Kasumi.Impact.Envelope.Thermometer.critical_irrational
#print axioms Kasumi.Impact.Envelope.Thermometer.heat_irrational
#print axioms Kasumi.Impact.Envelope.Thermometer.energy_irrational
