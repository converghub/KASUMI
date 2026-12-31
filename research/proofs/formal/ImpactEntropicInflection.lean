import ImpactEntropicEnds

/-! A universal inflection point for the secant representation of
entropy. The numerical bracket is rational and follows from explicit
finite exponential bounds. The sign theorem is over the whole
open interval and uses no floating-point decisions. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Echo Real Set

variable {x y : ℝ}

def approximation (x : ℝ) := 2*x + 2*x^4/((1-x)*(1+x)^2)
def bend (x : ℝ) := L x - approximation x
def derivativeB (x : ℝ) := 2*x^2*(1-3*x)/((1-x)^2*(1+x)^3)

theorem bend_deriv (hx : 0 ≤ x) (hs : x < 1) : HasDerivAt bend (derivativeB x) x := by
  have hl := sub_pos.mpr hs
  have hr : 0 < 1+x := by positivity
  have h := hasDerivAt_id' x
  have hd := ((h.pow 4).const_mul 2).div
    ((h.const_sub 1).mul ((h.const_add 1).pow 2))
    (by change (1-x)*(1+x)^2 ≠ 0; positivity)
  apply ((L_deriv hx hs).sub ((h.const_mul 2).add hd)).congr_deriv
  unfold derivativeB
  field_simp
  ring

theorem bend_positive (hx : 0 < x) (hs : x ≤ 1/3) : 0 < bend x := by
  have h := inc hx (fun t ht => bend_deriv ht.1
    (ht.2.trans_lt (by linarith only [hs]))) (fun t ht => by
      have hp := ht.1
      have hq : 0 < 1-3*t := by linarith only [ht.2,hs]
      have hr : 0 < 1-t := by linarith only [ht.2,hs]
      unfold derivativeB
      positivity)
  rwa [show bend 0 = 0 by simp [bend,L,approximation]] at h

theorem bend_drop (hx : 1/3 ≤ x) (hy : x < y) (hs : y < 1) : bend y < bend x := by
  have hp : 0 ≤ x := by linarith only [hx]
  have h := inc hy (fun t ht => (bend_deriv (hp.trans ht.1) (ht.2.trans_lt hs)).neg)
    (fun t ht => by
      have h₀ := hp.trans_lt ht.1
      have h₁ : 1-3*t < 0 := by linarith only [hx,ht.1]
      have h₂ := sub_pos.mpr (ht.2.trans hs)
      exact neg_pos.mpr (div_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (by positivity) h₁) (by positivity)))
  exact neg_lt_neg_iff.mp h

def lowerCut : ℝ := 439292817/1000000000
def upperCut : ℝ := 439292818/1000000000

theorem bend_lower : 0 < bend lowerCut := by
  have e : 0 < 1+lowerCut := by norm_num [lowerCut]
  have f : 0 < 1-lowerCut := by norm_num [lowerCut]
  have h : 0 ≤ approximation lowerCut := by norm_num [approximation,lowerCut]
  have k : approximation lowerCut ≤ 1 := by norm_num [approximation,lowerCut]
  rw [bend,sub_pos,L,←log_div e.ne' f.ne',Real.lt_log_iff_exp_lt (div_pos e f)]
  refine (Real.exp_bound' h k (by decide : 0 < 15)).trans_lt ?_
  norm_num [approximation,lowerCut,Finset.sum_range_succ,Nat.factorial_succ]

theorem bend_upper : bend upperCut < 0 := by
  have e : 0 < 1+upperCut := by norm_num [upperCut]
  have f : 0 < 1-upperCut := by norm_num [upperCut]
  have h : 0 ≤ approximation upperCut := by norm_num [approximation,upperCut]
  rw [bend,sub_neg,L,←log_div e.ne' f.ne',Real.log_lt_iff_lt_exp (div_pos e f)]
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg h 15)
  norm_num [approximation,upperCut,Finset.sum_range_succ,Nat.factorial_succ]

theorem bend_root : ∃ c ∈ Ioo lowerCut upperCut, bend c = 0 := by
  have h : lowerCut ≤ upperCut := by norm_num [lowerCut,upperCut]
  have hc : ContinuousOn bend (Icc lowerCut upperCut) := fun _ ht =>
    (bend_deriv ((by norm_num [lowerCut] : 0 ≤ lowerCut).trans ht.1)
      (ht.2.trans_lt (by norm_num [upperCut]))).continuousAt.continuousWithinAt
  exact intermediate_value_Ioo' h hc ⟨bend_upper,bend_lower⟩

def inflection := Classical.choose bend_root

theorem inflection_spec : inflection ∈ Ioo lowerCut upperCut ∧ bend inflection = 0 :=
  Classical.choose_spec bend_root

theorem inflection_interval : inflection ∈ Ioo (1/3:ℝ) (1/2) :=
  ⟨(by norm_num [lowerCut] : (1:ℝ)/3 < lowerCut).trans inflection_spec.1.1,
    inflection_spec.1.2.trans (by norm_num [upperCut])⟩

theorem bend_left (hx : 0 < x) (hc : x < inflection) : 0 < bend x := by
  rcases le_total x (1/3) with h|h
  · exact bend_positive hx h
  exact inflection_spec.2.symm.trans_lt
    (bend_drop h hc (inflection_interval.2.trans (by norm_num)))

theorem bend_right (hc : inflection < x) (hx : x < 1) : bend x < 0 :=
  (bend_drop inflection_interval.1.le hc hx).trans_eq inflection_spec.2

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.bend_deriv
#print axioms Kasumi.Impact.Entropic.bend_positive
#print axioms Kasumi.Impact.Entropic.bend_drop
#print axioms Kasumi.Impact.Entropic.bend_lower
#print axioms Kasumi.Impact.Entropic.bend_upper
#print axioms Kasumi.Impact.Entropic.bend_root
#print axioms Kasumi.Impact.Entropic.inflection_spec
#print axioms Kasumi.Impact.Entropic.inflection_interval
#print axioms Kasumi.Impact.Entropic.bend_left
#print axioms Kasumi.Impact.Entropic.bend_right
