import ExtraLowerSlow
import LargeLowerArithmetic

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
namespace Slow
open Large.Phase
variable {x u r : ℝ} {j : ℕ}
open Cert


def coef (f : ℕ → Prop) [DecidablePred f] : ℕ :=
  if f 1 then 803 else
  if f 2 then 810 else
  if f 3 then 822 else
  if f 4 then 837 else
  if f 5 then 854 else
  if f 6 then 874 else
  if f 7 then 894 else
  if f 8 then 914 else 1000

def slice (x : ℝ) := (coef (fun i => 8*|x| ≤ (i:ℝ)):ℝ)/1000*x

theorem slice_neg (x : ℝ) : slice (-x) = -slice x := by simp [slice]

theorem slice_zero : slice 0 = 0 := by simp [slice]

set_option maxHeartbeats 1000000 in
theorem small (hx : 0 ≤ x) :
    sinh x^2 - sin (3/5*x)^2 ≤ sinh (slice x)^2 := by
  unfold slice
  simp only [abs_of_nonneg hx,coef,Nat.cast_ofNat,Nat.cast_one]
  split
  · apply low hx (u:=1/8) (by linarith) <;> norm_num [diff,damped]
  split
  · apply low hx (u:=2/8) (by linarith) <;> norm_num [diff,damped]
  split
  · apply low hx (u:=3/8) (by linarith) <;> norm_num [diff,damped]
  split
  · apply low hx (u:=4/8) (by linarith) <;> norm_num [diff,damped]
  split
  · apply low hx (u:=5/8) (by linarith) <;> norm_num [diff,damped]
  split
  · apply low hx (u:=6/8) (by linarith) <;> norm_num [diff,damped]
  split
  · apply low hx (u:=7/8) (by linarith) <;> norm_num [diff,damped]
  split
  · apply low hx (u:=8/8) (by linarith) <;> norm_num [diff,damped]
  simpa using sub_le_self (sinh x^2) (sq_nonneg (sin (3/5*x)))

def clip (M N : ℕ) := coef (fun i => 16*M ≤ i*N)*M

theorem clipped_eq (M N : ℕ) (hN : 0 < N) :
    slice (2*M/N)/2 = (clip M N:ℝ)/(1000*N) := by
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have h (i : ℕ) : 8*|(2:ℝ)*M/N| ≤ (i:ℝ) ↔ 16*M ≤ i*N := by
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*M/N),← mul_div_assoc,div_le_iff₀ hn,
      show (8:ℝ)*(2*M)=16*M by ring]
    exact_mod_cast Iff.rfl
  unfold slice clip
  simp only [coef,h,Nat.cast_mul]
  ring

def amount (h w Q S U D : ℕ) (g : Grid) :=
  count h w (fun y x => cost S (clip (U*delta (g y x) Q) (D*Q)) (1000*(D*Q)))

omit [NeZero h] [NeZero w] in
theorem amount_le {Q S D : ℕ} (g : Grid) (hQ : 0 < Q) (hS : 0 < S) (hD : 0 < D) (U : ℕ) :
    Potential.energy univ (fun i : Label h w => slice (2*((U:ℝ)/D)*value Q g i)) ≤
      (amount h w Q S U D g:ℝ)/S := by
  rw [amount,count_sum,sum_div]
  apply sum_le_sum
  intro i _
  dsimp only
  refine le_trans ?_ (cost_le hS (Nat.mul_pos (show 0<1000 by decide) (Nat.mul_pos hD hQ))
    (clip (U*delta (g i.1.val i.2.val) Q) (D*Q)))
  rw [Nat.cast_mul 1000,Nat.cast_ofNat,← clipped_eq _ _ (Nat.mul_pos hD hQ),
    Nat.cast_mul,Nat.cast_mul,← mul_assoc,← div_mul_div_comm,← value_abs]
  rw [mul_div_assoc]
  rcases le_total 0 (value Q g i) with hz|hz
  · rw [abs_of_nonneg hz]
  rw [abs_of_nonpos hz,mul_neg,slice_neg,neg_div,Tilt.price_neg]

end Slow

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Slow.small
#print axioms Kasumi.Grid.Extra.Slow.amount_le
