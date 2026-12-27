import BoxPowerTails

/-! A quantitative approach to the exponential factor on fine partitions, uniform in every positive order. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

open BuriedFV
variable {X : List ℝ} {x : ℝ}

variable (n : ℕ) (w : Small X)
def gap (n : ℕ) (X : List ℝ) := mult n 1 X - mult n 0 X

include w
theorem gap_nonneg : 0≤gap n X := by
  have h := product_cage n w
  exact sub_nonneg.mpr (h.left.trans h.right)

theorem mesh_gap (u : ℝ) (hh : ∀ z∈X, z≤u) :
    (1-u)*gap n X ≤ mult n 1 X * P X (n+1) := by
  induction X with
  | nil => simp [gap,mult,P]
  | cons x X ih =>
    have hw := drop_head w
    have hx := w.nonneg x List.mem_cons_self
    have hm := point w (List.mem_cons_self (a:=x))
    have he := product_cage n hw
    have hv := (rational_bounds n hx).1.trans (rational_bounds n hx).2
    have hc := (cage n hx (by linarith only [hm])).1.trans hv
    have hp := (pair_pos hx hm).le.trans hc
    have hq : (1-u)*(rational n 1 x - rational n 0 x) ≤ rational n 1 x*x^(n+1) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (pow_nonneg hx _))
      rw [(rational_width n hx).1,pair,←mul_div_assoc,div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (sub_le_sub_left (hh x List.mem_cons_self) _) (pow_nonneg hx _)) (by positivity)
    have hs := mul_le_mul_of_nonneg_right hq ((transfer_pos hw).le.trans he.floor)
    have ht := mul_le_mul_of_nonneg_left (ih hw (fun z hz => hh z (List.mem_cons_of_mem _ hz))) hp
    unfold gap at ht ⊢
    rw [mult_cons,mult_cons,Pcons]
    have hu := mul_le_mul_of_nonneg_left (he.left.trans he.right)
      (mul_nonneg hp (pow_nonneg hx (n+1)))
    linarith only [hs,ht,hu]

theorem mesh_rate (hn : 1≤n) (hu : 0≤x) (hl : x≤1/2) (hh : ∀ z∈X, z≤x) :
    gap n X ≤ (decay X.sum+4*x) * P X (n+1) := by
  have hv := List.sum_nonneg w.nonneg
  have hm := moment_cap w n hh
  have hx : x≤1 := by linarith only [hl]
  have ht := hm.trans ((mul_le_of_le_one_left (pow_nonneg hu n)
      (show X.sum≤1 by linarith only [w.upper])).trans (pow_le_of_le_one hu hx (by omega)))
  have he := product_cage n w
  have hy : mult n 1 X≤decay X.sum+x := by linarith only [ht,he.left,product_width n w]
  have hd : decay X.sum≤1 := he.right.trans he.top
  have ha : mult n 1 X≤(1-x)*(decay X.sum+4*x) := by
    linarith only [hy,mul_le_mul_of_nonneg_left hd hu,mul_le_mul_of_nonneg_left hl hu]
  apply le_of_mul_le_mul_left _ (show 0<1-x by linarith only [hl])
  rw [←mul_assoc]
  exact (mesh_gap n w x hh).trans (mul_le_mul_of_nonneg_right ha (Pnonneg w _))

omit w in
theorem sole (s : ℝ) (hs : 0≤s) : (1+s)*gap n [s] = P [s] (n+1) := by
  simpa [gap,mult,P] using
    ((congrArg (fun z => (1+s)*z) (rational_width n hs).1).trans
      (mul_div_cancel₀ _ (by positivity)))

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.gap_nonneg
#print axioms Kasumi.PressureBox.mesh_gap
#print axioms Kasumi.PressureBox.mesh_rate
#print axioms Kasumi.PressureBox.sole
