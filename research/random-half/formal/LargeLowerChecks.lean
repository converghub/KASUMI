import LargeLowerSlice

/-! Small natural-number folds for the finite certificates. -/
namespace Kasumi.Grid.Large.Cert
open Finset

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => f i && every f i

theorem test {n : ℕ} {f : ℕ → Bool} (he : every f n = true) (i : ℕ) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at he
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h
    · exact he.1
    exact ih he.2 h

def acc (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => acc f i + f i

theorem acc_nat (f : ℕ → ℕ) (n : ℕ) : acc f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [acc]
  | succ n ih => rw [acc,ih,sum_range_succ]

def delta (a b : ℕ) := a-b+(b-a)

theorem delta_cast (a b : ℕ) : (delta a b : ℝ) = |(a:ℝ)-b| := by
  unfold delta
  rcases Nat.le_total a b with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]


end Kasumi.Grid.Large.Cert
#print axioms Kasumi.Grid.Large.Cert.test
