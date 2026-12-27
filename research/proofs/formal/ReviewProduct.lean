import ReviewCage
import BoxPowerTails

/-! Transfer the local enclosure to a product. The bounds on a subinterval
of coefficients apply to arbitrary s and t in [0,1] with s ≤ t. -/
noncomputable section
namespace Kasumi.InstrumentReview
open BuriedFV PressureBox

variable {n : ℕ} {x z s t : ℝ} {X : List ℝ}

theorem basic_product (n : ℕ) (w : Small X) (hs : 0 ≤ s) (hst : s ≤ t) :
    0 ≤ mult n s X ∧ mult n s X ≤ mult n t X := by
  induction X with
  | nil => simp [mult]
  | cons x X ih =>
    obtain ⟨hu,hv⟩ := ih (drop_head w)
    have hx := w.nonneg x List.mem_cons_self
    have hh := point w (List.mem_cons_self (a:=x))
    have hp := (normalized n hx (by linarith only [hh])).1.trans (local_mono n hx hs)
    have hl := local_mono n hx hst
    rw [mult_cons,mult_cons]
    exact ⟨mul_nonneg hp hu,mul_le_mul hl hv hu (hp.trans hl)⟩

theorem enclosed (w : Small X) (hn : 1 ≤ n) (hz : ∀ x∈X, x ≤ z) (hu : z < 1) :
    mult n (bot n z) X ≤ decay X.sum ∧ decay X.sum ≤ mult n (top n z) X := by
  induction X with
  | nil => simp [mult,decay]
  | cons x X ih =>
    have hw := drop_head w
    have hx := w.nonneg x List.mem_cons_self
    have ha := hz x List.mem_cons_self
    obtain ⟨a,b⟩ := ih hw (fun y hy => hz _ (List.mem_cons_of_mem _ hy))
    obtain ⟨l,r⟩ := local_inside hn hx ha hu
    have hl := (coefficient_limits n (hx.trans ha) hu.le).1
    have hp := (basic_product n hw hl le_rfl).1
    have he : decay (x+X.sum) = decay x * decay X.sum := by
      rw [decay,decay,decay,←Real.exp_add]
      ring_nf
    rw [mult_cons,mult_cons,List.sum_cons,he]
    exact ⟨mul_le_mul l a hp (Real.exp_pos _).le,mul_le_mul r b (hp.trans a)
      ((Real.exp_pos _).le.trans r)⟩

theorem linear_width (n : ℕ) (hx : 0 ≤ x) (s t : ℝ) :
    (1+x)*(rational n t x-rational n s x)=(t-s)*x^(n+1) := by
  rw [rational,rational,←sub_div,mul_div_cancel₀ _ (show 1+x ≠ 0 by positivity),
    numerator,numerator,add_sub_add_left_eq_sub,←sub_mul]

theorem upper_product (n : ℕ) (w : Small X) (hs : 0≤s) (hst : s≤t) (ht : t≤1) :
    denominator X*(mult n t X - mult n s X) ≤ (t-s)*P X (n+1) := by
  induction X with
  | nil => simp [mult,P]
  | cons x X ih =>
    have hw := drop_head w
    have hx := w.nonneg x List.mem_cons_self
    have hu : x ≤ 1 := by linarith only [point w (List.mem_cons_self (a:=x))]
    have hp : 0 ≤ denominator X := le_trans
      (add_nonneg zero_le_one (List.sum_nonneg hw.nonneg)) (denominator_bound hw)
    have hcap := (mul_le_mul_of_nonneg_left
      (basic_product n hw (hs.trans hst) ht).2 hp).trans (mult_cap n hw)
    have hstep : (1+x)*rational n s x ≤ 1 := by
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity : 0 < 1+x)).mp
        ((local_mono n hx (hst.trans ht)).trans (cage n hx hu).2)
    have h0 := (basic_product n hw hs hst).2
    have ht1 := mul_le_of_le_one_right
      (mul_nonneg (sub_nonneg.mpr hst) (pow_nonneg hx (n+1))) hcap
    rw [← linear_width n hx s t] at ht1
    have ht2 := mul_le_of_le_one_left (mul_nonneg hp (sub_nonneg.mpr h0)) hstep
    rw [denominator_cons,mult_cons,mult_cons,Pcons]
    linarith only [ht1,ht2,ih hw,linear_width n hx s t]

theorem lower_product (n : ℕ) (w : Small X) (hs : 0≤s) (hst : s≤t) :
    (t-s)*transfer X*(P X (n+1)+P X (n+2)) ≤ mult n t X - mult n s X := by
  induction X with
  | nil => simp [transfer,mult,P]
  | cons x X ih =>
    have hw := drop_head w
    have hx := w.nonneg x List.mem_cons_self
    have hh := point w (List.mem_cons_self (a:=x))
    have hu : x ≤ 1 := by linarith only [hh]
    have hf := (product_cage n hw).floor.trans
      (basic_product n hw le_rfl (hs.trans hst)).2
    have hc := (cage n hx hu).1.trans (local_mono n hx hs)
    have hdiff := sub_nonneg.mpr (local_mono n hx hst)
    have step : (t-s)*pair x*(x^(n+1)+x^(n+2)) ≤ rational n t x-rational n s x := by
      apply le_of_mul_le_mul_left _ (show 0 < 1+x by positivity)
      rw [linear_width n hx s t,pair,pow_succ _ (n+1)]
      have h := mul_nonneg (sub_nonneg.mpr hst)
        (mul_nonneg (sq_nonneg x) (pow_nonneg hx (n+1)))
      have hp := mul_div_cancel₀ (1-x) (show 1+x ≠ 0 by positivity)
      linear_combination h + ((t-s) * (x^(n+1)+x^(n+1)*x))*hp
    have h1 := mul_le_mul step hf (transfer_pos hw).le hdiff
    have h2 := mul_le_mul hc (ih hw)
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hst) (transfer_pos hw).le)
        (add_nonneg (Pnonneg hw _) (Pnonneg hw _))) ((pair_pos hx hh).le.trans hc)
    have h3 : transfer (x::X)=pair x*transfer X := by simp [transfer]
    rw [h3,mult_cons,mult_cons,Pcons,Pcons]
    linarith only [h1,h2]

theorem width_subinterval (n : ℕ) (w : Small X) (hs : 0≤s) (hst : s≤t) (ht : t≤1) :
    (t-s)*decay X.sum*P X (n+1) ≤ mult n t X - mult n s X ∧
    (1+X.sum)*(mult n t X - mult n s X) ≤ (t-s)*P X (n+1) := by
  have dt := sub_nonneg.mpr hst
  refine ⟨?_,(mul_le_mul_of_nonneg_right (denominator_bound w)
    (sub_nonneg.mpr (basic_product n w hs hst).2)).trans (upper_product n w hs hst ht)⟩
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (decay_cap w) dt)
    (Pnonneg w (n+1))).trans ?_
  rw [← mul_assoc, mul_assoc _ (1+P X 3),add_mul,one_mul]
  have hh : X.sum^2 ≤ 1 := pow_le_one₀ (List.sum_nonneg w.nonneg) (by linarith only [w.upper])
  refine le_trans ?_ (lower_product n w hs hst)
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    ((mixed w n).trans (mul_le_of_le_one_left (Pnonneg w _) hh)))
    (mul_nonneg dt (transfer_pos w).le)

def cappedGap (n : ℕ) (z : ℝ) (X : List ℝ) := mult n (top n z) X - mult n (bot n z) X

theorem capped_width (n : ℕ) (w : Small X) (hz : 0≤z) (hu : z≤1) :
    z * |stepDiff n| * decay X.sum * P X (n+1) ≤ cappedGap n z X ∧
    (1+X.sum)*cappedGap n z X ≤ z * |stepDiff n| * P X (n+1) := by
  obtain ⟨a,b,c₁⟩ := coefficient_limits n hz hu
  have h := width_subinterval n w a b c₁
  rw [coefficient_width n hz] at h
  exact h

end Kasumi.InstrumentReview
#print axioms Kasumi.InstrumentReview.basic_product
#print axioms Kasumi.InstrumentReview.enclosed
#print axioms Kasumi.InstrumentReview.linear_width
#print axioms Kasumi.InstrumentReview.upper_product
#print axioms Kasumi.InstrumentReview.lower_product
#print axioms Kasumi.InstrumentReview.width_subinterval
#print axioms Kasumi.InstrumentReview.capped_width
