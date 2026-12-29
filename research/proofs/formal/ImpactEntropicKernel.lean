import ImpactEntropicShape
import ImpactBend

/-! Freeze the final compression coordinate x while differentiating in
a dummy coordinate t. Two reciprocal affine terms give an exact chord.
Pair them to obtain a lower bound uniform up to the formal cap. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Set Echo

variable {a b c g x t : ℝ}

def frozen (x g t : ℝ) := -(1-g*x)*J g t
def slope (x g t : ℝ) := -(1-g*x)*kernel g t
def polynomial (a b c t : ℝ) := (1-t)*denom a b c t

theorem partial_fractions (hg : 1 < g) (ht : 0 ≤ t) (hs : g*t < 1) (x : ℝ) :
    slope x g t = (x-t)/(1-t)*(1/(1-g*t)) + (x+t)/(1+t)*(1/(1-g*(-t))) -
      2*x/((1-t)*(1+t)) := by
  have hp := zero_lt_one.trans hg
  have h₁ := sub_pos.mpr (width_lt hg ht hs)
  have h₂ := sub_pos.mpr hs
  have h₃ : 0 < 1+t := by positivity
  have h₄ : 0 < 1+g*t := by positivity
  rw [slope,kernel,mul_neg,sub_neg_eq_add]
  field_simp
  ring

theorem reciprocal (p : Three a b c x) (ht : t ∈ Icc (-x) x) :
    chord a b c (fun g => 1/(1-g*t)) = triple a b c * t^2 / denom a b c t := by
  obtain ⟨ha,hb,hc,_⟩ := sizes p ht
  unfold chord triple denom
  field_simp
  ring

theorem expansion (p : Three a b c x) (ht : t ∈ Icc 0 x) :
    chord a b c (fun g => slope x g t) = triple a b c * t^2 *
      ((x-t)/polynomial a b c t + (x+t)/polynomial a b c (-t)) := by
  have hv : t ∈ Icc (-x) x := ⟨(neg_nonpos.mpr p.left.width.le).trans ht.1,ht.2⟩
  have hw : -t ∈ Icc (-x) x := ⟨neg_le_neg ht.2,neg_le.mp hv.1⟩
  obtain ⟨ha,hb,hc,_⟩ := sizes p hv
  have k : chord a b c (fun g => slope x g t) =
      (x-t)/(1-t)*chord a b c (fun g => 1/(1-g*t)) +
      (x+t)/(1+t)*chord a b c (fun g => 1/(1-g*(-t))) := by
    rw [chord,partial_fractions p.left.first ht.1 (sub_pos.mp ha),
      partial_fractions p.right.first ht.1 (sub_pos.mp hb),
      partial_fractions (p.right.first.trans p.right.order) ht.1 (sub_pos.mp hc),chord,chord]
    ring
  rw [k,reciprocal p hv,reciprocal p hw,polynomial,polynomial,sub_neg_eq_add,neg_sq,←div_div,←div_div]
  ring

theorem combined (p : Three a b c x) (ht : t ∈ Icc 0 x) :
    0 < polynomial a b c t ∧ 0 < polynomial a b c (-t) ∧
    polynomial a b c t * polynomial a b c (-t) ≤ 1 := by
  have hv : t ∈ Icc (-x) x := ⟨(neg_nonpos.mpr p.left.width.le).trans ht.1,ht.2⟩
  have hw : -t ∈ Icc (-x) x := ⟨neg_le_neg ht.2,neg_le.mp hv.1⟩
  obtain ⟨ha,hb,hc,hp⟩ := sizes p hv
  obtain ⟨ha',hb',hc',hq⟩ := sizes p hw
  have h₀ := sub_pos.mpr (width_lt p.left.first ht.1 (sub_pos.mp ha))
  have h₁ : 0 < 1-(-t) := by linarith only [ht.1]
  have aux (u : ℝ) : (1-u*t)*(1-u*(-t)) ≤ 1 := by
    linarith only [sq_nonneg (u*t)]
  have h₂ : (1-t)*(1-(-t)) ≤ 1 := by linarith only [sq_nonneg t]
  refine ⟨mul_pos h₀ hp.1,mul_pos h₁ hq.1,?_⟩
  have mul₁ {u v : ℝ} (hu : u ≤ 1) (hv' : 0 < v) (h : v ≤ 1) : u*v ≤ 1 :=
    (mul_le_mul_of_nonneg_right hu hv'.le).trans (by rw [one_mul]; exact h)
  have h := mul₁ (mul₁ (mul₁ h₂ (mul_pos ha ha') (aux a))
    (mul_pos hb hb') (aux b)) (mul_pos hc hc') (aux c)
  unfold polynomial denom
  linarith only [h]

theorem paired {u v : ℝ} (hx : 0 < x) (ht : t ∈ Icc 0 x)
    (hu : 0 < u) (hv : 0 < v) (hk : u*v ≤ 1) :
    2*(x^2-t^2)/x ≤ (x-t)/u + (x+t)/v := by
  have hp := sub_nonneg.mpr ht.2
  have hq := add_nonneg hx.le ht.1
  have he : 0 ≤ x^2-t^2 := by linarith only [mul_nonneg hp hq]
  have h₀ : x^2-t^2 ≤ (x-t)/u*((x+t)/v) := by
    rw [div_mul_div_comm,le_div_iff₀ (mul_pos hu hv)]
    linarith only [mul_le_mul_of_nonneg_left hk he]
  have h₁ : (2*(x^2-t^2))^2 ≤ 4*(x^2-t^2)*x^2 := by
    linarith only [mul_nonneg he (sq_nonneg t)]
  have h₂ : 4*(x^2-t^2) ≤ ((x-t)/u + (x+t)/v)^2 := by
    linarith only [h₀,sq_nonneg ((x-t)/u - (x+t)/v)]
  rw [div_le_iff₀ hx]
  apply le_of_sq_le_sq _ (mul_nonneg (add_nonneg (div_nonneg hp hu.le)
    (div_nonneg hq hv.le)) hx.le)
  rw [mul_pow _ x]
  exact h₁.trans (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))

theorem slope_floor (p : Three a b c x) (ht : t ∈ Icc 0 x) :
    triple a b c * t^2 * (2*(x^2-t^2)/x) ≤ chord a b c (fun g => slope x g t) := by
  obtain ⟨hu,hv,hk⟩ := combined p ht
  rw [expansion p ht]
  exact mul_le_mul_of_nonneg_left (paired p.left.width ht hu hv hk)
    (mul_nonneg (triple_pos p).le (sq_nonneg _))

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.partial_fractions
#print axioms Kasumi.Impact.Entropic.reciprocal
#print axioms Kasumi.Impact.Entropic.expansion
#print axioms Kasumi.Impact.Entropic.combined
#print axioms Kasumi.Impact.Entropic.paired
#print axioms Kasumi.Impact.Entropic.slope_floor
