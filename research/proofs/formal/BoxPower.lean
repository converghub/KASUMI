import BoxClip
import BuriedFVBias

/-! Two multiplicative bounds on the exact width of a product of rational exponential enclosures. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

open BuriedFV
variable {X : List ℝ} {x : ℝ}

def denominator (X : List ℝ) := (X.map fun x => 1+x).prod

theorem denominator_cons (x : ℝ) (X : List ℝ) :
    denominator (x::X)=(1+x)*denominator X := by simp [denominator]

variable (n : ℕ) (w : Small X)
include w
theorem mult_cap : denominator X * mult n 1 X ≤ 1 := by
  induction X with
  | nil => simp [denominator,mult]
  | cons x X ih =>
    have hw := drop_head w
    have hx := w.nonneg x List.mem_cons_self
    have hm := point w (List.mem_cons_self (a:=x))
    have ha : (1+x)*rational n 1 x ≤ 1 := by
      simpa [mul_comm,ne_of_gt (show 0<1+x by positivity)] using
        (le_div_iff₀ (show 0<1+x by positivity)).mp (cage n hx (by linarith only [hm])).2
    have hb : 0≤(1+x)*rational n 1 x := mul_nonneg (by positivity)
      ((Real.exp_pos _).le.trans (rational_bounds n hx).2)
    rw [denominator_cons,mult_cons,mul_mul_mul_comm]
    exact (mul_le_of_le_one_right hb (ih hw)).trans ha

theorem denominator_bound : 1+X.sum≤denominator X := by
  induction X with
  | nil => simp [denominator]
  | cons x X ih =>
    have hx := w.nonneg x List.mem_cons_self
    have hv := List.sum_nonneg (drop_head w).nonneg
    rw [denominator_cons,List.sum_cons]
    linarith only [mul_le_mul_of_nonneg_left (ih (drop_head w))
      (show 0≤1+x by positivity),mul_nonneg hx hv]

theorem mult_upper :
    denominator X*(mult n 1 X - mult n 0 X) ≤ P X (n+1) := by
  induction X with
  | nil => simp [denominator,mult,P]
  | cons x X ih =>
    have hw := drop_head w
    have hx := w.nonneg x List.mem_cons_self
    have he := product_cage n hw
    have hv := List.sum_nonneg hw.nonneg
    have hd : 0≤denominator X := (show 0≤1+X.sum by positivity).trans (denominator_bound hw)
    have hh : (1+x)*rational n 0 x≤1 := by
      exact (mul_le_mul_of_nonneg_left ((rational_bounds n hx).1.trans
        (rational_bounds n hx).2) (by positivity)).trans
        (by
          rw [mul_comm]
          exact (le_div_iff₀ (show 0<1+x by positivity)).mp (cage n hx (by linarith only [point w (List.mem_cons_self (a:=x))])).2)
    have hr : (1+x)*(rational n 1 x-rational n 0 x)=x^(n+1) := by
      rw [(rational_width n hx).1,mul_div_cancel₀ _ (by positivity)]
    have hh₁ := mul_le_of_le_one_right (pow_nonneg hx (n+1)) (mult_cap n hw)
    rw [←hr] at hh₁
    have hh₂ := mul_le_of_le_one_left (mul_nonneg hd
      (sub_nonneg.mpr (he.left.trans he.right))) hh
    rw [denominator_cons,mult_cons,mult_cons,Pcons]
    linarith only [hh₁,hh₂,ih hw,hr]

theorem mult_lower :
    transfer X*(P X (n+1)+P X (n+2)) ≤ mult n 1 X - mult n 0 X := by
  induction X with
  | nil => simp [transfer,mult,P]
  | cons x X ih =>
    have hw := drop_head w
    have hx := w.nonneg x List.mem_cons_self
    have hp := point w (List.mem_cons_self (a:=x))
    have he := product_cage n hw
    have hc := (cage n hx (by linarith only [hp])).1
    have h1 : pair x*(x^(n+1)+x^(n+2)) ≤ rational n 1 x-rational n 0 x := by
      rw [(rational_width n hx).1,pair,div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [pow_succ _ (n+1)]
      linarith only [mul_nonneg (sq_nonneg x) (pow_nonneg hx (n+1))]
    have h2 := mul_le_mul h1 (he.floor.trans (he.left.trans he.right))
      (transfer_pos hw).le (sub_nonneg.mpr ((rational_bounds n hx).1.trans (rational_bounds n hx).2))
    have h3 := mul_le_mul hc (ih hw)
      (mul_nonneg (transfer_pos hw).le (add_nonneg (Pnonneg hw _) (Pnonneg hw _)))
      ((pair_pos hx hp).le.trans hc)
    have h4 : transfer (x::X)=pair x*transfer X := by simp [transfer]
    rw [h4,mult_cons,mult_cons,Pcons,Pcons]
    linarith only [h2,h3]

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.denominator_cons
#print axioms Kasumi.PressureBox.mult_cap
#print axioms Kasumi.PressureBox.denominator_bound
#print axioms Kasumi.PressureBox.mult_upper
#print axioms Kasumi.PressureBox.mult_lower
