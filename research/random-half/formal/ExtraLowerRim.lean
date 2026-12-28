import LargeLowerLayout

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
open Large.Window
namespace Rim
variable {f g : Fin 128 → ℝ} {M : ℝ} {k r : ℕ}


def Y (k : ℕ) : ℝ := if k=0 ∨ 8≤k then 0 else 1/128

def link (k r : ℕ) : ℝ :=
  if k=0 then (min r 64:ℕ)/8192
  else if k=7 then -((r-64:ℕ):ℝ)/8192 else 0

theorem link_zero (k : ℕ) : link k 0 = 0 := by
  simp [link]

theorem link_end (k : ℕ) : link k 128 = Y (k+1)-Y k := by
  by_cases hk : k=0
  · subst k; norm_num [link,Y]
  by_cases hv : k=7
  · subst k; norm_num [link,Y]
  by_cases hh : 8 ≤ k
  · simp [link,Y,hk,hv,hh,show 8 ≤ k+1 by omega]
  simp [link,Y,hk,hv,hh,show ¬8 ≤ k+1 by omega]

theorem pos (k : ℕ) : 0 ≤ Y k := by unfold Y; split <;> norm_num

def slope (y : ℕ) := ((128:ℕ):ℝ) * |link (y/128) (y%128+1) - link (y/128) (y%128)|

theorem slope_bound (y : ℕ) : slope y ≤ 1/64 ∧
    (slope y = 0 ∨ Window.point Y 128 y ≤ 1/2) := by
  have hr : y%128 < 128 := Nat.mod_lt _ (by decide)
  generalize hk : y/128 = k
  unfold slope Window.point start
  rw [hk]
  clear hk
  generalize y%128 = r at hr ⊢
  by_cases hk0 : k=0
  · subst k
    by_cases h : r < 64
    · have ht : (r:ℝ) ≤ 63 := by exact_mod_cast (show r ≤ 63 by omega)
      simp only [link,if_true,min_eq_left (show r+1 ≤ 64 by omega),min_eq_left h.le,Y]
      norm_num
      constructor
      · rw [← abs_of_nonneg (by norm_num : (0:ℝ) ≤ 128),← abs_mul,abs_le]
        constructor <;> linarith only
      right
      linarith only [ht]
    simp [link,min_eq_right (show 64 ≤ r+1 by omega),min_eq_right (le_of_not_gt h)]
  by_cases hk7 : k=7
  · subst k
    by_cases h : r < 64
    · simp [link,Nat.sub_eq_zero_of_le (show r+1 ≤ 64 by omega),Nat.sub_eq_zero_of_le h.le]
    have ht : (64:ℝ) ≤ r := by exact_mod_cast (show 64 ≤ r by omega)
    simp only [link,if_neg (by decide : 7≠0),if_true,Y,Nat.cast_sub (show 64 ≤ r+1 by omega),
      Nat.cast_sub (show 64 ≤ r by omega)]
    norm_num
    constructor
    · rw [← abs_of_nonneg (by norm_num : (0:ℝ) ≤ 128),← abs_mul,abs_le]
      constructor <;> linarith only
    right
    linarith only [ht]
  simp [link,hk0,hk7]

theorem stable (k r : ℕ) (hr : r ≤ 128) :
    start Y 128 k r + |Y k-Y (k+1)+link k r| *r + |link k r| *(128-(r:ℝ)) ≤ 1 := by
  have hn : 0 ≤ (r:ℝ) := Nat.cast_nonneg _
  have ht : (r:ℝ) ≤ 128 := by exact_mod_cast hr
  by_cases hk0 : k=0
  · subst k
    by_cases h : r ≤ 64
    · have ha : (r:ℝ) ≤ 64 := by exact_mod_cast h
      norm_num [Y,link,min_eq_left h,start]
      rw [abs_of_nonpos (by linarith only [ha]),abs_of_nonneg (by positivity)]
      linarith only [sq_nonneg ((r:ℝ)-64)]
    norm_num [Y,link,min_eq_right (show 64 ≤ r by omega),start]
    rw [abs_of_nonneg (by norm_num)]
    linarith only
  by_cases hk7 : k=7
  · subst k
    by_cases h : r ≤ 64
    · norm_num [Y,link,Nat.sub_eq_zero_of_le h,start]
      rw [abs_of_nonneg (by norm_num)]
      linarith only
    have ha : (64:ℝ) ≤ r := by exact_mod_cast (show 64 ≤ r by omega)
    simp only [Y,link,Nat.cast_sub (show 64 ≤ r by omega),start]
    norm_num
    rw [abs_of_nonneg (by linarith only [ht]),abs_of_nonpos (by linarith only [ha])]
    linarith only [sq_nonneg ((r:ℝ)-64)]
  by_cases hu : 8 ≤ k
  · norm_num [Y,link,hk0,hk7,hu,show 8 ≤ k+1 by omega,start]
  norm_num [Y,link,hk0,hk7,hu,show ¬8 ≤ k+1 by omega,start]
  linarith only

end Rim

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Rim.link_end
#print axioms Kasumi.Grid.Extra.Rim.slope_bound
#print axioms Kasumi.Grid.Extra.Rim.stable
