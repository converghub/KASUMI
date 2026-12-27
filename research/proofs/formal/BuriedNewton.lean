import BuriedSymmetric

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable (xs : List ℝ)

theorem newton (n : ℕ) :
    convolution (negatives xs) (coeffs xs) n = -(n:ℝ)*coeffs xs n := by
  induction xs generalizing n with
  | nil =>
    cases n <;> simp [negatives,testSum,coeffs,convolution]
  | cons p xs ih =>
    cases n with
    | zero => simp [convolution]
    | succ n =>
      rw [convolve_extend,ih,ih,coeffs]
      push_cast
      ring

def update (S C : ℕ → ℝ) (n : ℕ) (k : ℕ) :=
  if k = n+1 then -convolution S C k/k else C k

def table (S : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun k => if k = 0 then 1 else 0
  | n+1 => update S (table S n) n

theorem table_exact {S : ℕ → ℝ} (n : ℕ) (hS : ∀ j ≤ n, S j = negatives xs j)
    (k : ℕ) (hk : k ≤ n) : table S n k = coeffs xs k := by
  induction n generalizing k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hk
    simp [table,coefficient_zero]
  | succ n ih =>
    have he : ∀ j ≤ n, table S n j = coeffs xs j :=
      ih (fun j hj => hS j (Nat.le.step hj))
    rw [table,update]
    split_ifs with hc
    · subst k
      have hh : convolution S (table S n) (n+1) =
          convolution (negatives xs) (coeffs xs) (n+1) := by
        refine sum_congr rfl fun j hj => ?_
        rw [hS _ (Nat.sub_le _ _),he j (Nat.le_of_lt_succ (mem_range.mp hj))]
      rw [hh,newton,neg_mul,neg_neg,mul_div_cancel_left₀ _ (by positivity)]
    exact he k (by omega)

theorem above (n : ℕ) (hn : xs.length < n) : coeffs xs n = 0 := by
  induction xs generalizing n with
  | nil => cases n with
    | zero => omega
    | succ n => rfl
  | cons p xs ih =>
    rw [List.length_cons] at hn
    cases n with
    | zero => omega
    | succ n => rw [coeffs,ih _ (by omega),ih _ (by omega),mul_zero,add_zero]

theorem top (p : ℝ) :
    coeffs (p::xs) (p::xs).length = (p+3)*coeffs xs xs.length := by
  rw [List.length_cons,coeffs,above _ _ (by omega),zero_add]

end Kasumi.Buried
#print axioms Kasumi.Buried.newton
#print axioms Kasumi.Buried.table_exact
#print axioms Kasumi.Buried.above
#print axioms Kasumi.Buried.top
