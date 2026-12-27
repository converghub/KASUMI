import SimplexFiniteProbe

/-! A strictly positive quadratic map can fail the first Bernstein
box. Mixed signs are inconclusive, and subdivision may be needed. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

def origin2 : Pt Plane := ![0,0]
def right2 : Pt Plane := ![1,0]
def mid2 : Pt Plane := ![1/2,0]

theorem corners_inside : Inside origin2 ∧ Inside right2 ∧ Inside mid2 := by
  have h (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) : Inside (![a,0] : Pt Plane) := by
    constructor
    · intro i; fin_cases i <;> simp [ha]
    · simp [slack,Fin.sum_univ_two,hb]
  exact ⟨h 0 le_rfl zero_le_one,h 1 zero_le_one le_rfl,h (1/2) (by norm_num) (by norm_num)⟩

theorem mid_weight (w : Word Plane) :
    weight w origin2 + weight w right2 ≤ 4 * weight w mid2 := by
  have h (f : Side Plane) : bary f mid2 = (bary f origin2 + bary f right2)/2 := by
    cases f with
    | none => norm_num [bary,slack,Fin.sum_univ_two,mid2,origin2,right2]
    | some i => fin_cases i <;> norm_num [bary,coord,mid2,origin2,right2]
  simp only [weight,Fin.prod_univ_two,h]
  have hp := bary_nonneg corners_inside.1
  have hq := bary_nonneg corners_inside.2.1
  linarith [mul_nonneg (hp (w 0)) (hq (w 1)),mul_nonneg (hq (w 0)) (hp (w 1))]

theorem midpoint_condition {F : Field Plane} (hF : ∀ a, Poly 2 (F a))
    {J : Corners Plane ℤ} {s : ℝ} (hs : 0 < s) (hJ : Scaled F J s)
    {σ l r : ℤ} (H : Oriented (mixed2 J) σ l r) :
    |det2 F origin2| + |det2 F right2| ≤ 4 * |det2 F mid2| := by
  have hc := corners_inside
  rw [← (orientation2 hF hs hJ H hc.1).2.1,← (orientation2 hF hs hJ H hc.2.1).2.1,
      ← (orientation2 hF hs hJ H hc.2.2).2.1]
  rw [det2_integer hF hs hJ,det2_integer hF hs hJ,det2_integer hF hs hJ]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  have h₀ : 0 < σ * grouped (mixed2 J) w := H.positive.trans_le (oriented_all H w).1
  have h₁ : 0 < (σ : ℝ) * coefficient (mixed2 J) s w := by
    rw [coefficient,← mul_div_assoc]
    exact div_pos (by exact_mod_cast h₀) (decScale_pos hs _)
  linarith [mul_le_mul_of_nonneg_right (mid_weight w) h₁.le]

def regularBend := bend (1/2) (1/8) (1/8)

theorem regular_bend_positive (x : Pt Plane) (hx : Inside x) :
    1/64 ≤ det2 regularBend x := by
  rw [regularBend,bend_det]
  linarith [sq_nonneg (x 0 - 1/2),hx.1 1]

theorem regular_bend_rejected {J : Corners Plane ℤ} {s : ℝ} (hs : 0 < s)
    (hJ : Scaled regularBend J s) (σ l r : ℤ) : ¬Oriented (mixed2 J) σ l r := by
  intro h
  have he := midpoint_condition (bend_degree _ _ _) hs hJ h
  norm_num [regularBend,bend_det,origin2,right2,mid2] at he
  norm_num [abs_of_pos (show 0 < (17/64:ℝ) by norm_num),abs_of_pos (show 0 < (1/64:ℝ) by norm_num)] at he

theorem scaled_regular_bend : ∃ J, Scaled regularBend J 8 := by
  let J : Corners Plane ℤ := fun z =>
    let b : ℤ := if z = some 0 then 8 else 0
    let c : ℤ := if z = some 1 then 8 else 0
    ![![b-4,-1],![c+1,b-4]]
  refine ⟨J,?_⟩
  intro z i j
  obtain ⟨h₁,h₂,h₃,h₄⟩ := bend_jac (1/2) (1/8) (1/8) (knot z)
  have hz₁ : ((if z = some 0 then 8 else 0 : ℤ) : ℝ) = 8 * knot z 0 := by
    by_cases h : z = some 0
    · simp [h,knot]
    · simp [h,Ne.symm h,knot]
  have hz₂ : ((if z = some 1 then 8 else 0 : ℤ) : ℝ) = 8 * knot z 1 := by
    by_cases h : z = some 1
    · simp [h,knot]
    · simp [h,Ne.symm h,knot]
  fin_cases i <;> fin_cases j
  · change (((if z = some 0 then 8 else 0 : ℤ) - 4 : ℤ) : ℝ) =
      8 * jac (bend (1/2) (1/8) (1/8)) 0 0 (knot z)
    rw [h₁,Int.cast_sub,hz₁]; norm_num; ring
  · change ((-1:ℤ) : ℝ) = 8 * jac (bend (1/2) (1/8) (1/8)) 0 1 (knot z)
    rw [h₂]; norm_num
  · change (((if z = some 1 then 8 else 0 : ℤ) + 1 : ℤ) : ℝ) =
      8 * jac (bend (1/2) (1/8) (1/8)) 1 0 (knot z)
    rw [h₃,Int.cast_add,hz₂]; norm_num; ring
  · change (((if z = some 0 then 8 else 0 : ℤ) - 4 : ℤ) : ℝ) =
      8 * jac (bend (1/2) (1/8) (1/8)) 1 1 (knot z)
    rw [h₄,Int.cast_sub,hz₁]; norm_num; ring

end Kasumi.Simplex

#print axioms Kasumi.Simplex.corners_inside
#print axioms Kasumi.Simplex.mid_weight
#print axioms Kasumi.Simplex.midpoint_condition
#print axioms Kasumi.Simplex.regular_bend_positive
#print axioms Kasumi.Simplex.regular_bend_rejected
#print axioms Kasumi.Simplex.scaled_regular_bend
