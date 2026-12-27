import FiniteWidthResponsePeak

/-! An endpoint-only certificate for every subinterval. It needs no stationary-point calculation in the returned response. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

variable {f : ℕ → ℝ} {a b : ℝ}

theorem endpoint_control (hf : Split (derivative p) n f) (hc : (derivative p).coeff n≠0)
    (hm : Mesh n f) (hs : ∀ i, i<n → 1≤f i ∧ f i+1≤B) (hb : Budget p B 1 1)
    (ha : 0≤a) (hx : a≤x) (hx' : x≤b) (hb' : b≤B) (hw : b-a≤1) :
    |2*p.eval x-p.eval a-p.eval b|≤1 := by
  have hg : Split (derivative (-p)) n f := by simpa [Split,derivative_neg] using hf
  have hu : (derivative (-p)).coeff n≠0 := by simpa [derivative_neg] using hc
  have hv : Budget (-p) B 1 1 := by
    intro x y h₁ h₂ h₃ h₄
    rw [eval_neg,eval_neg,neg_sub_neg,abs_sub_comm]
    exact hb _ _ h₁ h₂ h₃ h₄
  have he := endpoint_upper hg hu hm hs hv ha hx hx' hb' hw
  rw [eval_neg,eval_neg,eval_neg] at he
  exact abs_le.mpr ⟨by linarith only [he],endpoint_upper hf hc hm hs hb ha hx hx' hb' hw⟩

theorem endpoint_unit (hn : 1≤n) (hr : 0<r) (h : Active n r)
    (ha : 0≤a) (hx : a≤x) (hx' : x≤b) (hb : b≤edge r) (hw : b-a≤1) :
    |2*(potential n r).eval x-(potential n r).eval a-(potential n r).eval b|≤1 := by
  obtain ⟨f,hf,ht⟩ := field_slots hr h
  refine endpoint_control hf (field_leader hn hr) ?_ ?_ (sufficient hn hr h) ha hx hx' hb hw
  · intro i j hij hj
    linarith only [(ht i (hij.trans hj)).2,node_le hr hij hj.le,(ht j hj).1]
  intro i hi
  constructor
  · linarith only [(node_inside hn hr hi.le).1,(ht i hi).1]
  unfold edge
  linarith only [(node_inside hn hr (show i+1≤n from hi)).2,(ht i hi).2]

theorem endpoint_design (hn : 1≤n) (h : Eligible n d)
    (ha : 0≤a) (hx : a≤x) (hx' : x≤b) (hb : b≤1) (hw : b-a≤d) :
    |2*(design n d).eval x-(design n d).eval a-(design n d).eval b|≤amount n d := by
  obtain ⟨ha',_,hb',hw'⟩ := unit_inverse h.1 ha (hx.trans hx') hb hw
  have hu := endpoint_unit hn (ratio_pos h.1) h.2 ha'
    (div_le_div_of_nonneg_right hx h.1.1.le)
    (div_le_div_of_nonneg_right hx' h.1.1.le) hb' hw'
  simp only [design,eval_mul,eval_C,value_zoom,←div_eq_inv_mul]
  rw [mul_left_comm (2:ℝ),←mul_sub,←mul_sub,abs_mul,abs_mul,sign_abs,one_mul,
    abs_of_pos (amount_pos h.1 n)]
  exact mul_le_of_le_one_right (amount_pos h.1 n).le hu

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.endpoint_control
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.endpoint_unit
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.endpoint_design
