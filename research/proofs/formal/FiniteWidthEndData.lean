import FiniteWidthCriticalSign

/-! Three endpoint differences in the common normalization. Their coefficients determine finite rational enclosures of the critical scaled width. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

theorem field_total (n : ℕ) (r : ℝ) :
    (potential n r).eval 1-(potential n r).eval 0=1 := by
  simpa only [value_jump,zero_add] using (congrArg (eval (0:ℝ)) (equation n r)).trans
    (target_zero n r)

theorem field_difference (n : ℕ) (r : ℝ) :
    (field n r).eval 1-(field n r).eval 0= -2*(n:ℝ)^2*r := by
  simpa only [value_jump,zero_add] using (congrArg (eval (0:ℝ)) (field_equation n r)).trans
    (left_rate n r)

theorem field_turn (n : ℕ) (r : ℝ) :
    (derivative (field n r)).eval 1-(derivative (field n r)).eval 0=
      4*(n:ℝ)^2*((n:ℝ)^2-1)*r^2/3 := by
  have h := congrArg derivative (field_equation n r)
  rw [←jump_deriv] at h
  simpa only [value_jump,zero_add] using (congrArg (eval (0:ℝ)) h).trans
    (left_acceleration n r)

theorem clear_left (hr : 0<r) (h : clear n r) : 1≤node n r 1 := by
  rw [node,one_le_div hr];exact h

theorem left_decreasing (hn : 1≤n) (hr : 0<r) (h : clear n r)
    (hxy : x<y) (hy : y≤node n r 1) :
    (field n r).eval y<(field n r).eval x := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope _ _ hxy (field n r).continuousOn
    (fun v _ => (field n r).hasDerivAt v)
  have ht := (cap_shape hn hr h).1 c (hc.2.le.trans hy)
  rw [he,div_lt_iff₀ (sub_pos.mpr hxy),zero_mul,sub_neg] at ht
  exact ht

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.field_total
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.field_difference
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.field_turn
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.clear_left
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.left_decreasing
