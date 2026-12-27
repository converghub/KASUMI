import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! A two-cell averaging step. No connectivity, mesh scale, or graph
Laplacian assumption is necessary for the ordering argument. -/
noncomputable section
namespace Kasumi.CaseForce

variable {ι : Type*} [DecidableEq ι] {i j : ι} {x y : ι → ℝ}

/-- A single inward transfer at negative residuals, indexed in increasing order. -/
structure Pinch (i j : ι) (x y : ι → ℝ) : Prop where
  rest : ∀ k, k ≠ i → k ≠ j → x k = y k
  total : x i + x j = y i + y j
  outer : x i < y i
  split : y i < y j
  inner : y j < x j
  neg : x j < 0

namespace Pinch

omit [DecidableEq ι] in
theorem distinct (h : Pinch i j x y) : i ≠ j := by
  intro e
  exact h.split.ne (congrArg y e)

/-- Both the signed residual vector and its magnitude vector undergo the same
doubly stochastic update. -/
theorem mixture (h : Pinch i j x y) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a+b=1 ∧
      y = a • x + b • (x ∘ Equiv.swap i j) ∧
      (fun t => |y t|) = a • (fun t => |x t|) + b • ((fun t => |x t|) ∘ Equiv.swap i j) := by
  have lt := h.outer.trans (h.split.trans h.inner)
  let a := (x j - y i) / (x j - x i)
  let b := (y i - x i) / (x j - x i)
  have pos := sub_pos.mpr lt
  have ha : 0 < a := div_pos (sub_pos.mpr (h.split.trans h.inner)) pos
  have hb : 0 < b := div_pos (sub_pos.mpr h.outer) pos
  have hab : a+b=1 := by
    dsimp [a,b]
    rw [← add_div]
    exact (div_eq_one_iff_eq pos.ne').mpr (by ring)
  have ei : y i = a * x i + b * x j := by
    dsimp [a,b]
    field_simp
    ring
  have ej : y j = a * x j + b * x i := by
    linear_combination -h.total - ei - (x i + x j) * hab
  have other (k : ι) (hi : k ≠ i) (hj : k ≠ j) : Equiv.swap i j k = k :=
    Equiv.swap_apply_of_ne_of_ne hi hj
  refine ⟨a,b,ha,hb,hab,?_,?_⟩
  · funext t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    by_cases ti : t = i
    · rw [ti,Equiv.swap_apply_left,ei]
    by_cases tj : t = j
    · rw [tj,Equiv.swap_apply_right,ej]
    rw [other t ti tj, ← h.rest t ti tj, ← add_mul, hab, one_mul]
  · funext t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    have xn := lt.trans h.neg
    have yn := h.inner.trans h.neg
    by_cases ti : t = i
    · rw [ti,Equiv.swap_apply_left,abs_of_neg xn,abs_of_neg h.neg,
        abs_of_neg (h.split.trans yn),ei,mul_neg,mul_neg,neg_add]
    by_cases tj : t = j
    · rw [tj,Equiv.swap_apply_right,abs_of_neg xn,abs_of_neg h.neg,
        abs_of_neg yn,ej,mul_neg,mul_neg,neg_add]
    rw [other t ti tj, ← h.rest t ti tj, ← add_mul, hab, one_mul]


/-- This covers nonseparable scores. Only symmetry in this pair is needed. -/
theorem decreases (h : Pinch i j x y) {F : (ι → ℝ) → ℝ}
    (hc : ConvexOn ℝ Set.univ F) (hs : F (x ∘ Equiv.swap i j) = F x) :
    F y ≤ F x := by
  obtain ⟨a,b,ha,hb,hab,hxy,_⟩ := h.mixture
  rw [hxy]
  apply (hc.2 (Set.mem_univ x) (Set.mem_univ (x ∘ Equiv.swap i j))
    ha.le hb.le hab).trans_eq
  rw [smul_eq_mul,smul_eq_mul,hs,← add_mul,hab,one_mul]

theorem strict (h : Pinch i j x y) {F : (ι → ℝ) → ℝ}
    (hc : StrictConvexOn ℝ Set.univ F) (hs : F (x ∘ Equiv.swap i j) = F x) :
    F y < F x := by
  obtain ⟨a,b,ha,hb,hab,hxy,_⟩ := h.mixture
  have hne : x ≠ x ∘ Equiv.swap i j := by
    intro e
    have ee := congrFun e i
    rw [Function.comp_apply,Equiv.swap_apply_left] at ee
    exact (h.outer.trans (h.split.trans h.inner)).ne ee
  rw [hxy]
  apply (hc.2 (Set.mem_univ x) (Set.mem_univ (x ∘ Equiv.swap i j)) hne
    ha hb hab).trans_eq
  rw [smul_eq_mul,smul_eq_mul,hs,← add_mul,hab,one_mul]

variable [Fintype ι]

theorem one_equal (h : Pinch i j x y) : ∑ t, |y t| = ∑ t, |x t| := by
  obtain ⟨a,b,_,_,hab,_,habsy⟩ := h.mixture
  change ∑ t, (fun l => |y l|) t = _
  conv_lhs => arg 2; rw [habsy]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Equiv.sum_comp (Equiv.swap i j) (fun t => |x t|),← add_mul,hab,one_mul]

theorem strict_powers (h : Pinch i j x y) (p : ℝ) (hp : 1 < p) :
    (∑ t, |y t| ^ p) < ∑ t, |x t| ^ p := by
  obtain ⟨a,b,ha,hb,hab,_,habsy⟩ := h.mixture
  have step (t : ι) : |y t| = a * |x t| + b * |x (Equiv.swap i j t)| :=
    congrFun habsy t
  have cvx := strictConvexOn_rpow hp
  calc
    _ < ∑ t, (a * |x t| ^ p + b * |x (Equiv.swap i j t)| ^ p) := by
      apply Finset.sum_lt_sum
      · intro t _
        rw [step]
        exact cvx.convexOn.2 (Set.mem_Ici.mpr (abs_nonneg _)) (Set.mem_Ici.mpr (abs_nonneg _)) ha.le hb.le hab
      · refine ⟨i,Finset.mem_univ _,?_⟩
        rw [step,Equiv.swap_apply_left]
        have lt := h.outer.trans (h.split.trans h.inner)
        have hn : |x i| ≠ |x j| := by
          rw [abs_of_neg (lt.trans h.neg),abs_of_neg h.neg]
          exact ne_of_gt (neg_lt_neg lt)
        exact cvx.2 (Set.mem_Ici.mpr (abs_nonneg _)) (Set.mem_Ici.mpr (abs_nonneg _)) hn ha hb hab
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
        Equiv.sum_comp (Equiv.swap i j) (fun t => |x t| ^ p),← add_mul,hab,one_mul]

end Pinch

/-- The same pair gives every prescribed positive deterioration factor on
some common unit direction. The direction depends on the factor. -/
theorem direction {r s u v : ℝ} (hdet : r*v ≠ u*s) {K : ℝ} (hk : 0 < K) :
    ∃ a b : ℝ, a^2 + b^2 = 1 ∧ a*r+b*s < 0 ∧ 0 < a*u+b*v ∧
      |a*u+b*v| = K * |a*r+b*s| := by
  let d := r*v-u*s
  let x := -(v+K*s)*d
  let y := (u+K*r)*d
  have h0 : 0 < d^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hdet)
  have f : x*r+y*s = -d^2 := by dsimp [x,y,d]; ring
  have g : x*u+y*v = K*d^2 := by dsimp [x,y,d]; ring
  have hp : 0 < x^2 + y^2 := by
    rcases eq_or_ne x 0 with e|e
    · have yn : y ≠ 0 := by
        intro ey
        rw [e,ey,zero_mul,zero_mul,add_zero] at f
        exact (ne_of_gt h0) (by linarith)
      exact add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero yn)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero e) (sq_nonneg y)
  let n := Real.sqrt (x^2+y^2)
  have np : 0 < n := Real.sqrt_pos.mpr hp
  have norm : (x/n)^2+(y/n)^2=1 := by
    rw [div_pow,div_pow,←add_div,show n^2 = x^2+y^2 from Real.sq_sqrt hp.le,div_self hp.ne']
  have e1 : x/n*r+y/n*s = -d^2/n := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,f]
  have e2 : x/n*u+y/n*v = K*d^2/n := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,g]
  refine ⟨x/n,y/n,norm,?_,?_,?_⟩
  · rw [e1]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos h0) np
  · rw [e2]
    exact div_pos (mul_pos hk h0) np
  · rw [e1,e2,abs_of_pos (div_pos (mul_pos hk h0) np),neg_div,abs_neg,
      abs_of_pos (div_pos h0 np),mul_div_assoc]

end Kasumi.CaseForce

#print axioms Kasumi.CaseForce.Pinch.distinct
#print axioms Kasumi.CaseForce.Pinch.mixture
#print axioms Kasumi.CaseForce.Pinch.decreases
#print axioms Kasumi.CaseForce.Pinch.strict
#print axioms Kasumi.CaseForce.Pinch.one_equal
#print axioms Kasumi.CaseForce.Pinch.strict_powers
#print axioms Kasumi.CaseForce.direction
