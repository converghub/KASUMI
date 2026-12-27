import BuriedRecovery

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {d x : ℝ} {n : ℕ}
variable (D : ℝ) (b : ℝ → ℝ) (y α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
  (i : I) (T : Train a) (t : ℝ) (k : Fits a d n x)

def amplification (z w e m : ℝ) := e*penalty z w + m*|w|

def choice (z e m : ℝ) := if e ≤ m then 0 else sensitivity z/2

theorem tuned {z e m : ℝ} (hz : 1 ≤ z) (he : 0 ≤ e) (hm : 0 ≤ m) (w : ℝ) :
    amplification z (choice z e m) e m = (e+min e m)*sensitivity z/2 ∧
    (e+min e m)*sensitivity z/2 ≤ amplification z w e m := by
  have hs := (sensitivity_range hz).1
  have hu := (abs_le.mp (le_refl |w|)).2
  have hv := (abs_le.mp (le_refl |w-sensitivity z/2|)).1
  unfold amplification choice
  rw [penalty_eq hz,penalty_eq hz]
  by_cases h : e ≤ m
  · rw [if_pos h,min_eq_left h,zero_sub,abs_neg,abs_zero,abs_of_nonneg (div_nonneg hs (show (0:ℝ) ≤ 2 by norm_num))]
    exact ⟨by ring, by linarith only [mul_le_mul_of_nonneg_left hu he,
      mul_le_mul_of_nonneg_left hv he,mul_le_mul_of_nonneg_right h (abs_nonneg w)]⟩
  rw [if_neg h,min_eq_right (le_of_not_ge h),sub_self,abs_zero,abs_of_nonneg (div_nonneg hs (show (0:ℝ) ≤ 2 by norm_num))]
  exact ⟨by ring, by linarith only [mul_le_mul_of_nonneg_left hu hm,
    mul_le_mul_of_nonneg_left hv hm,
    mul_le_mul_of_nonneg_right (le_of_not_ge h) (abs_nonneg (w-sensitivity z/2))]⟩

theorem stable {s u v w e m : ℝ} (ht : t ∈ Icc 0 (window a)) (hs : 0 ≤ s)
    (hu : |sample D b y α T s w-u| ≤ e) (hv : |meanExcess D b y α T s-v| ≤ m) :
    |readShock D b y α L hL T t-factor a s t*(u+w*v)| ≤ factor a s t*(e+|w| *m) := by
  have hh : 0 < lag a s := add_pos_of_pos_of_nonneg (window_pos a) (div_nonneg hs (show (0:ℝ) ≤ 2 by norm_num))
  have hz : 0 ≤ factor a s t := div_nonneg (mul_nonneg (by norm_num) ht.1) hh.le
  rw [recover D b y α L hL T t ht hs w,←mul_sub,abs_mul,abs_of_nonneg hz,
    add_sub_add_comm,←mul_sub]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add hu (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hv (abs_nonneg w)))) hz

end Kasumi.Buried
#print axioms Kasumi.Buried.tuned
#print axioms Kasumi.Buried.stable
