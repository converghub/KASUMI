import ImpactBracketPower

/-!
The secant of a power is evaluated by multiplication of upper triangular matrices,
including coincident arguments. Every product uses nonnegative integers and a common
dyadic denominator.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket

def divided (x y : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => divided x y n * x + y^n

theorem difference (x y : ℝ) (n : ℕ) :
    (x-y) * divided x y n = x^n - y^n := by
  induction n with
  | zero => simp [divided]
  | succ n ih =>
    rw [divided, mul_add, ← mul_assoc, ih, pow_succ, pow_succ]
    ring

theorem divided_add (x y : ℝ) (n m : ℕ) :
    divided x y (n+m) = divided x y n * x^m + y^n * divided x y m := by
  induction m with
  | zero => simp [divided]
  | succ m ih =>
    rw [← Nat.add_assoc, divided, ih, divided, pow_add, pow_succ]
    ring

theorem diagonal (x : ℝ) (n : ℕ) : divided x x (n+1) = ((n:ℝ)+1) * x^n := by
  induction n with
  | zero => simp [divided]
  | succ n ih =>
    rw [divided, ih, pow_succ, Nat.cast_succ]
    ring

structure Jet where
  x : ℕ
  y : ℕ
  d : ℕ

def pair (ceiling : Bool) (p : ℕ) (a b : Jet) : Jet :=
  ⟨times ceiling p a.x b.x, times ceiling p a.y b.y,
    times ceiling p a.d b.x + times ceiling p b.d a.y⟩

def base (ceiling : Bool) (p : ℕ) (u v : ℚ) : Jet :=
  ⟨baseGrid ceiling p u, baseGrid ceiling p v, scale p⟩

def jet (ceiling : Bool) (p : ℕ) (a : Jet) : ℕ → ℕ → Jet
  | 0, _ => ⟨scale p, scale p, 0⟩
  | k+1, n =>
    if n = 0 then ⟨scale p, scale p, 0⟩ else if n = 1 then a else
      let b := jet ceiling p a k (n/2)
      let c := pair ceiling p b b
      if n % 2 = 0 then c else pair ceiling p c a

theorem units_add (p a b : ℕ) : value p (a+b) = value p a + value p b := by
  rw [value, value, value, Nat.cast_add, add_div]

theorem bounded_product {p : ℕ} (a : ℕ) {b : ℕ} (hb : value p b ≤ 1) :
    value p (times true p a b) ≤ value p a := by
  have h := Nat.mul_le_mul_left a ((value_le_one p b).mp hb)
  unfold value
  apply div_le_div_of_nonneg_right _ (scale_pos_real p).le
  exact Nat.cast_le.mpr ((Nat.div_le_iff_le_mul (scale_pos p)).mpr
    (Nat.sub_le_sub_right (Nat.add_le_add_right h _) 1))

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.difference
#print axioms Kasumi.Impact.Port.GridBox.divided_add
#print axioms Kasumi.Impact.Port.GridBox.diagonal
#print axioms Kasumi.Impact.Port.GridBox.units_add
#print axioms Kasumi.Impact.Port.GridBox.bounded_product
