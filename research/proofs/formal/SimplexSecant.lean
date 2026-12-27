import SimplexInverse
import Mathlib.Analysis.Normed.Module.Convex

/-! The secant map of a quadratic element is its Jacobian at the
midpoint. Nonvanishing of the Jacobian on a convex set therefore
implies injectivity on that entire set. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {x y : Pt I} {F : Field I} {A : Tensor I} {Z : Scalar I} {p : Scalar I}

theorem linear_monomial (a : Power I) (ha : total a ≤ 1) :
    mon a = (fun _ => 1) ∨ ∃ j, mon a = coord j := by
  by_cases h : total a = 0
  · exact Or.inl (mon_zeroth a h)
  obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ i, a i = 0 by
    intro hz
    exact h (by simp [total,hz]))
  have ht : a i = 1 := by have := exp_le a i; omega
  have hl : total (lower a i) = 0 := by have := lower_degree a i hi; omega
  refine Or.inr ⟨i,funext fun z => ?_⟩
  simpa [D_mon,mon_zeroth _ hl,ht,coord] using (euler_term a i z).symm

theorem mon_split (a : Power I) (i : I) (hi : a i ≠ 0) :
    mon a = fun z => coord i z * mon (lower a i) z := by
  funext z
  rw [mon_axis a i,mon_lower,coord,← mul_assoc,← pow_succ',Nat.sub_add_cancel
    (Nat.one_le_iff_ne_zero.mpr hi)]

omit [Fintype I] [DecidableEq I] in
theorem midpoint_value (x y : Pt I) (i : I) :
    midpoint ℝ x y i = (x i + y i) / 2 := by
  rw [midpoint_eq_smul_add,Pi.smul_apply,Pi.add_apply,smul_eq_mul,invOf_eq_inv]
  ring

theorem secant_coord (x y : Pt I) (i : I) :
    ∑ j, D j (coord i) (midpoint ℝ x y) * (y j - x j) = coord i y - coord i x := by
  simp [(hasD_coord _ _ _).der,coord]

theorem secant_pair (x y : Pt I) (i k : I) :
    ∑ j, D j (fun z => coord i z * coord k z) (midpoint ℝ x y) * (y j - x j) =
      coord i y * coord k y - coord i x * coord k x := by
  simp only [D_mul (poly_coord _) (poly_coord _),add_mul,mul_right_comm (D _ _ _) (coord _ _),
    sum_add_distrib,mul_assoc (coord _ _),← sum_mul,← mul_sum,secant_coord]
  simp only [coord,midpoint_value]
  ring

theorem secant (hp : Poly 2 p) (x y : Pt I) :
    ∑ i, D i p (midpoint ℝ x y) * (y i - x i) = p y - p x := by
  induction hp with
  | term a ha =>
    by_cases h : total a = 0
    · simp only [mon_zeroth _ h,(hasD_const _ _ _).der,zero_mul,sum_const_zero,sub_self]
    obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ i, a i = 0 by
      intro hz
      exact h (by simp [total,hz]))
    rw [mon_split _ _ hi]
    have hl : total (lower a i) ≤ 1 := by have := lower_degree a i hi; omega
    rcases linear_monomial _ hl with he | ⟨k,he⟩
    · simpa only [he,mul_one] using secant_coord x y i
    · rw [he]; exact secant_pair x y i k
  | add h₁ h₂ ih₁ ih₂ =>
    simp only [D_add h₁ h₂,add_mul,sum_add_distrib,ih₁,ih₂]
    ring
  | scale s h ih =>
    simp only [D_scale h,mul_assoc,← mul_sum,ih]
    ring

theorem secant_action (hF : ∀ i, Poly 2 (F i)) (x y : Pt I) :
    fderiv ℝ (point F) (midpoint ℝ x y) (y-x) = point F y - point F x := by
  funext a
  rw [derivative_action hF]
  exact secant (hF a) x y

theorem inverse_secant (g : Geometry F A Z) (x y : Pt I) (i : I) :
    ∑ a, A i a (midpoint ℝ x y) * (F a y - F a x) = Z (midpoint ℝ x y) * (y i-x i) := by
  have he := derivative_left g (midpoint ℝ x y) (y-x) i
  rw [secant_action g.shape] at he
  exact he

theorem injective_convex (g : Geometry F A Z) {S : Set (Pt I)} (hc : Convex ℝ S)
    (hz : ∀ x ∈ S, Z x ≠ 0) : Set.InjOn (point F) S := by
  intro x hx y hy he
  funext i
  have h : Z (midpoint ℝ x y) * (y i-x i) = 0 := by
    rw [← inverse_secant g]
    exact sum_eq_zero fun a _ => by rw [show F a y = F a x from congrFun he.symm a,
      sub_self,mul_zero]
  exact (sub_eq_zero.mp ((mul_eq_zero_iff_left (hz _ (hc.midpoint_mem hx hy))).mp h)).symm

end Kasumi.Simplex

#print axioms Kasumi.Simplex.linear_monomial
#print axioms Kasumi.Simplex.mon_split
#print axioms Kasumi.Simplex.midpoint_value
#print axioms Kasumi.Simplex.secant_coord
#print axioms Kasumi.Simplex.secant_pair
#print axioms Kasumi.Simplex.secant
#print axioms Kasumi.Simplex.secant_action
#print axioms Kasumi.Simplex.inverse_secant
#print axioms Kasumi.Simplex.injective_convex
