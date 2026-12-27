import ReviewHybrid

/-! A product difference on a subinterval compared to its share of the full difference. Any one clock may be omitted from the excess estimate. -/
noncomputable section
namespace Kasumi.HybridSharp
open BuriedFV PressureBox InstrumentReview

def whole (n : ℕ) (X : List ℝ) := mult n 1 X - mult n 0 X

def excess (n : ℕ) (u v : ℝ) (X : List ℝ) :=
  mult n v X - mult n u X - (v-u)*whole n X

variable (n : ℕ) {X : List ℝ} {x u v m r : ℝ}

theorem local_affine (x u v : ℝ) :
    rational n v x - rational n u x = (v-u)*(rational n 1 x-rational n 0 x) := by
  unfold rational numerator
  ring

theorem exact_excess (x u v : ℝ) (X : List ℝ) :
    excess n u v (x::X) =
      rational n u x*excess n u v X +
      (v-u)*((rational n u x-rational n 0 x)*whole n X -
        (rational n 1 x-rational n 0 x)*(mult n 1 X-mult n v X)) := by
  simp only [excess,whole,mult_cons]
  linear_combination mult n v X * local_affine n x u v

theorem whole_nonneg (w : Small X) : 0 ≤ whole n X :=
  sub_nonneg.mpr ((product_cage n w).left.trans (product_cage n w).right)

theorem whole_floor (w : Small X) :
    (1-2*X.sum)*P X (n+1) ≤ whole n X := by
  refine le_trans ?_ (width_sharp w n).1
  exact mul_le_mul_of_nonneg_right (by
    rw [decay]
    linarith only [Real.add_one_le_exp (-(2*X.sum))]) (Pnonneg w _)

theorem power_le_total (w : Small X) : P X (n+1) ≤ X.sum := by
  apply (Pbound w n).trans
  simpa only [pow_one] using pow_le_pow_of_le_one (List.sum_nonneg w.nonneg)
    (show X.sum ≤ 1 by linarith only [w.upper]) (show 1 ≤ n+1 by omega)

theorem grow_excess (w : Small (x::X)) (ha : 0≤u) (hb : u≤v) (hc : v≤1)
    (hr : 0≤r) (he : excess n u v X ≤ (v-u)*r) :
    excess n u v (x::X) ≤ (v-u)*(r+x^(n+1)*P X (n+1)) := by
  have hX := drop_head w
  have hx := w.nonneg x List.mem_cons_self
  have hk := normalized n hx (by linarith only [point w (List.mem_cons_self (a:=x))])
  have hq := sub_nonneg.mpr hb
  have hr₀ := hk.1.trans (local_mono n hx ha)
  have hr₁ := (local_mono n hx (hb.trans hc)).trans hk.2
  have hd := (mul_le_mul_of_nonneg_left he hr₀).trans
    (mul_le_of_le_one_left (mul_nonneg hq hr) hr₁)
  have hw : rational n u x - rational n 0 x ≤ x^(n+1) :=
    (sub_le_sub_right (local_mono n hx (hb.trans hc)) _).trans (rational_width n hx).2
  have he₁ := mul_le_mul hw (product_width n hX) (whole_nonneg n hX)
    (pow_nonneg hx (n+1))
  have he₂ := mul_nonneg (sub_nonneg.mpr (local_mono n hx zero_le_one))
    (sub_nonneg.mpr (basic_product n hX (ha.trans hb) hc).2)
  rw [exact_excess,whole]
  linarith only [hd,mul_le_mul_of_nonneg_left he₁ hq,mul_nonneg hq he₂]

theorem omit_one (w : Small X) (ha : 0≤u) (hb : u≤v) (hc : v≤1)
    (hm : m=0 ∨ m∈X) :
    excess n u v X ≤ (v-u)*((X.sum-m)*P X (n+1)) := by
  induction X generalizing m with
  | nil => simp [whole,excess,mult,P]
  | cons x X ih =>
    have hX := drop_head w
    have hx := w.nonneg x List.mem_cons_self
    have px := pow_nonneg hx (n+1)
    have hq := sub_nonneg.mpr hb
    have ph := Pnonneg hX (n+1)
    by_cases h : m=x
    · subst m
      have h₀ := ih hX (m:=0) (Or.inl rfl)
      rw [sub_zero] at h₀
      refine (grow_excess n w ha hb hc (mul_nonneg (List.sum_nonneg hX.nonneg) ph) h₀).trans ?_
      apply mul_le_mul_of_nonneg_left _ hq
      rw [List.sum_cons,Pcons]
      linarith only [mul_le_mul_of_nonneg_left (power_le_total n hX) px]
    have hm' : m=0 ∨ m∈X := hm.imp_right (fun e => (List.mem_cons.mp e).resolve_left h)
    have hle : m≤X.sum := by
      rcases hm' with e|e
      · rw [e]
        exact List.sum_nonneg hX.nonneg
      exact List.single_le_sum hX.nonneg _ e
    refine (grow_excess n w ha hb hc (mul_nonneg (sub_nonneg.mpr hle) ph) (ih hX hm')).trans ?_
    apply mul_le_mul_of_nonneg_left _ hq
    have hp : x^(n+1) ≤ x := by
      simpa only [pow_one] using pow_le_pow_of_le_one hx
        (show x ≤ 1 by linarith only [point w (List.mem_cons_self (a:=x))])
        (show 1 ≤ n+1 by omega)
    rw [List.sum_cons,Pcons]
    linarith only [mul_le_mul_of_nonneg_right hp ph,
      mul_nonneg (show 0≤x+X.sum-m by linarith only [hx,hle]) px]

end Kasumi.HybridSharp
#print axioms Kasumi.HybridSharp.local_affine
#print axioms Kasumi.HybridSharp.exact_excess
#print axioms Kasumi.HybridSharp.whole_nonneg
#print axioms Kasumi.HybridSharp.whole_floor
#print axioms Kasumi.HybridSharp.power_le_total
#print axioms Kasumi.HybridSharp.grow_excess
#print axioms Kasumi.HybridSharp.omit_one
