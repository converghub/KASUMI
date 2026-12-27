import BoxPowerMesh

/-! At order zero refinement yields a different sharp lower factor. The upper endpoint is the backward Euler product. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

open BuriedFV
variable {X : List ℝ} {x : ℝ}

open Real

theorem low0 (X : List ℝ) : mult 0 0 X=transfer X := by
  have h : rational 0 0=pair := by ext z; simp [rational,numerator,poly,pair]
  simp [mult,transfer,h]

theorem high0 (x : ℝ) : rational 0 1 x=1/(1+x) := by
  simp [rational,numerator,poly]

theorem exp_bound_single (hx : 0≤x) :
    exp (-x) ≤ rational 0 1 x ∧ rational 0 1 x ≤ exp (-x)+x^2 := by
  rw [high0]
  constructor
  · rw [exp_neg,←one_div]
    apply one_div_le_one_div_of_le (by positivity)
    linarith only [add_one_le_exp x]
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (show 0≤1+x by positivity),
    mul_nonneg (sq_nonneg x) hx]

theorem exp_bound_product (w : Small X) :
    exp (-X.sum) ≤ mult 0 1 X ∧ mult 0 1 X ≤ exp (-X.sum)+P X 2 := by
  induction X with
  | nil => simp [P,mult]
  | cons x X ih =>
    have hw := drop_head w
    have hs := product_cage 0 hw
    have ha := (Real.exp_pos _).le.trans hs.right
    have hh : exp (-x)≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr (w.nonneg x List.mem_cons_self))
    have he := exp_bound_single (w.nonneg x List.mem_cons_self)
    have hp := ih hw
    rw [List.sum_cons,neg_add,exp_add,mult_cons,Pcons]
    refine ⟨mul_le_mul he.1 hp.1 (exp_pos _).le ((exp_pos _).le.trans he.1),?_⟩
    linarith only [mul_le_mul_of_nonneg_right he.2 ha,mul_le_mul_of_nonneg_left hp.2
      (exp_pos (-x)).le,mul_le_of_le_one_right (sq_nonneg x) hs.top,
      mul_le_of_le_one_left (Pnonneg hw 2) hh]

theorem zero_width (w : Small X) :
    exp (-X.sum)-decay X.sum≤gap 0 X ∧
      gap 0 X≤exp (-X.sum)-decay X.sum+P X 2+P X 3 := by
  have he := exp_bound_product w
  have hh := (product_cage 0 w).left
  rw [low0] at hh
  rw [gap,low0]
  refine ⟨sub_le_sub he.1 hh,?_⟩
  linarith only [he.2,decay_cap w,mul_le_of_le_one_left (Pnonneg w 3) (pair_le_one w)]

theorem zero_rate (w : Small X) (hu : 0≤x) (hl : x≤1) (hh : ∀ z∈X, z≤x) :
    gap 0 X≤exp (-X.sum)-decay X.sum+2*x*X.sum := by
  have hh₁ := moment_cap w 1 hh
  have hh₂ := (moment_cap w 2 hh).trans
    (mul_le_mul_of_nonneg_left (pow_le_of_le_one hu hl (by decide)) (List.sum_nonneg w.nonneg))
  linarith only [(zero_width w).2,hh₁,hh₂]

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.low0
#print axioms Kasumi.PressureBox.high0
#print axioms Kasumi.PressureBox.exp_bound_single
#print axioms Kasumi.PressureBox.exp_bound_product
#print axioms Kasumi.PressureBox.zero_width
#print axioms Kasumi.PressureBox.zero_rate
