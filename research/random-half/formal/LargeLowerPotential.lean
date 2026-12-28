import LargeLowerPade
import LargeLowerSlice

/-! A two-term generating-function envelope. The small second term absorbs all pair removals into small populations. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset
namespace Potential
open Tilt Real

def main (v : ℝ) := exp (v/(999/1000))
def extra (n : ℕ) (v : ℝ) := exp (4*v+(2000-n)/10)
def cap (n : ℕ) (v : ℝ) := main v + extra n v

theorem ratio (n k : ℕ) :
    (4:ℝ)*(n.choose k) * (n+1:ℝ) ≤ ((n+2).choose (k+1):ℝ) * (n+2:ℝ) := by
  by_cases he : k ≤ n
  · have ha := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_mul_succ_eq n k)
    have hb := congrArg (Nat.cast (R:=ℝ)) (Nat.succ_mul_choose_eq (n+1) k)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)] at ha
    simp only [Nat.succ_eq_add_one,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at ha hb
    rw [mul_assoc,ha]
    have ht : 4*((k:ℝ)+1)*(n+1-k:ℝ) ≤ (n+2:ℝ)^2 := by
      linarith only [sq_nonneg ((n:ℝ)-2*k)]
    refine le_of_mul_le_mul_left ?_ (show (0:ℝ)<n+2 by positivity)
    have h1 := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) ((n+2).choose (k+1)))
    have h2 := congrArg (fun r : ℝ => 4*r*(n+1-k:ℝ)) hb
    dsimp at h2
    linarith only [h1,h2]
  rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge he),Nat.cast_zero,mul_zero,zero_mul]
  positivity

theorem twice (n k : ℕ) :
    (4:ℝ)*(n.choose k) ≤ 2*((n+2).choose (k+1):ℝ) := by
  refine le_of_mul_le_mul_right ((ratio n k).trans ?_) (show (0:ℝ)<n+1 by positivity)
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) ((n+2).choose (k+1)))
    (Nat.cast_nonneg (α:=ℝ) n)]

theorem sharp {n : ℕ} (k : ℕ) (hn : 1000 ≤ n) :
    (4:ℝ)*(n.choose k) ≤ (1000/999)*((n+2).choose (k+1):ℝ) := by
  refine le_of_mul_le_mul_right ((ratio n k).trans ?_) (show (0:ℝ)<n+1 by positivity)
  have ht : (1000:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [mul_le_mul_of_nonneg_left ht
    (Nat.cast_nonneg (α:=ℝ) ((n+2).choose (k+1))),Nat.cast_nonneg (α:=ℝ) ((n+2).choose (k+1))]

theorem shrink (n : ℕ) (v : ℝ) : extra n v ≤ (5/4)*extra (n+2) v := by
  have ht := exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/5) (by norm_num)
  unfold extra
  push_cast
  rw [show 4*v+(2000-(n:ℝ))/10 = 1/5+(4*v+(2000-(n+2:ℝ))/10) by ring,exp_add]
  exact mul_le_mul_of_nonneg_right (ht.trans (by norm_num)) (exp_pos _).le

theorem budget (n k : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    4*(n.choose k:ℝ)*cap n v ≤ ((n+2).choose (k+1):ℝ) *
      ((1000/999)*main v + 4*extra (n+2) v) := by
  have hu : 0 ≤ main v := (exp_pos _).le
  have he : 0 ≤ extra (n+2) v := (exp_pos _).le
  have hw := mul_le_mul (twice n k) (shrink n v) (exp_pos _).le (by positivity)
  have hp := mul_nonneg (Nat.cast_nonneg (α:=ℝ) ((n+2).choose (k+1))) he
  unfold cap
  by_cases hn : 1000 ≤ n
  · linarith only [hw,hp,mul_le_mul_of_nonneg_right (sharp k hn) hu]
  have hu' : main v ≤ extra (n+2) v := by
    have ht : (n:ℝ) < 1000 := by exact_mod_cast lt_of_not_ge hn
    rw [main,extra,exp_le_exp,Nat.cast_add,Nat.cast_ofNat]
    linarith only [hv,ht]
  have h1 := mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg (α:=ℝ) ((n+2).choose (k+1)))
  linarith only [hw,hp,h1,mul_le_mul_of_nonneg_right (twice n k) hu]

end Potential

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.Potential.budget
