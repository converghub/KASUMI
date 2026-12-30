import ImpactPortLift

/-! Uniform conditioning from the step alone. A threefold rational bound on the exponential covers steps up to one relaxation time. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

variable {u h T B x y a b γ κ ν k : ℝ} {R L : ℝ → ℝ} {w : ℕ → ℝ} {n m j : ℕ}

theorem rational_exp (hh : 0 < h) : (1-h)*Real.exp (2*h) ≤ 1+h := by
  have hr := rectangle hh
  rw [cut,le_div_iff₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))] at hr
  linarith only [hr]

theorem cut_floor (hh : 0 < h) (hl : h ≤ 1) : 2/7 ≤ cut h := by
  have hu : Real.exp (2*(h/3)) ≤ 1+h := by
    apply (mul_le_mul_iff_of_pos_left (by linarith : 0 < 1-h/3)).mp
    linarith only [rational_exp (by positivity : 0 < h/3),mul_le_of_le_one_right hh.le hl]
  have he := pow_le_pow_left₀ (Real.exp_pos _).le hu 3
  rw [←Real.exp_nat_mul] at he
  rw [show ((↑(3:ℕ)):ℝ)*(2*(h/3)) = 2*h by norm_num; ring] at he
  rw [cut,le_div_iff₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))]
  linarith only [he,pow_le_of_le_one hh.le hl (by decide : (2:ℕ) ≠ 0),
    pow_le_of_le_one hh.le hl (by decide : (3:ℕ) ≠ 0)]

theorem speed_pos (hh : 0 < h) (hn : 0 < n) : 0 < speed h n :=
  (mul_pos (half_pos hh) (cut_interval hh).1).trans_le (speed_bounds hh hn).1

theorem speed_cut (hh : 0 < h) (hn : 0 < n) : speed h n + cut h < 1 := by
  rw [speed,sub_add_cancel]
  exact (div_lt_one (release_pos zero_lt_one (elapsed hh hn))).mpr
    (lag_strict zero_lt_one hh hn)

theorem face_bounds (hm : 0 < m) : 0 < face m ∧ face m ≤ 1 :=
  ⟨by unfold face; positivity,
    one_div_le_one_div_of_le zero_lt_one
      (one_le_pow₀ (show (1:ℝ) ≤ m by exact_mod_cast hm)) |>.trans (by norm_num)⟩

theorem weight_bounds (hm : 0 < m) (hn : 0 < n) : 0 < weight m n ∧ weight m n ≤ 1 :=
  ⟨div_pos (face_bounds hm).1 (Nat.cast_pos.mpr hn),
    (div_le_self (face_bounds hm).1.le (by exact_mod_cast hn : (1:ℝ) ≤ n)).trans
      (face_bounds hm).2⟩

def Safe (h : ℝ) (m n : ℕ) := speed h n + (2/7)*weight m n ≤ 1

theorem safe_unit (hm : 0 < m) (hn : 0 < n) (hh : 0 < h) (hl : h ≤ 1) : Safe h m n := by
  unfold Safe
  linarith only [cut_floor hh hl,speed_cut hh hn,(weight_bounds hm hn).2]

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.rational_exp
#print axioms Kasumi.Impact.Port.cut_floor
#print axioms Kasumi.Impact.Port.speed_pos
#print axioms Kasumi.Impact.Port.speed_cut
#print axioms Kasumi.Impact.Port.face_bounds
#print axioms Kasumi.Impact.Port.weight_bounds
#print axioms Kasumi.Impact.Port.safe_unit
