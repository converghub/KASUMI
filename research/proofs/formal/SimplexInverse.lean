import SimplexOrientation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Existence of a differentiable local physical representative. The
conclusion is local at every nonsingular point, including a neighborhood
in the polynomial extension of each boundary point. No global univalence
claim follows. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

open Filter
open scoped Topology

variable {F u : Field I} {A : Tensor I} {Z : Scalar I} {x : Pt I} {n : ℕ}

theorem mon_contDiff (a : Power I) (s : Finset I) :
    ContDiff ℝ 1 (fun x : Pt I => ∏ i ∈ s, x i ^ a i) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact contDiff_const
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact ((contDiff_apply ℝ ℝ i).pow _).mul ih

theorem poly_contDiff {p : Scalar I} (hp : Poly n p) : ContDiff ℝ 1 p := by
  induction hp with
  | term a _ => exact mon_contDiff a univ
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | scale _ _ h => exact contDiff_const.mul h

theorem point_contDiff (hF : ∀ j, Poly 2 (F j)) : ContDiff ℝ 1 (point F) :=
  contDiff_pi.mpr fun i => poly_contDiff (hF i)

theorem derivative_column (hF : ∀ j, Poly 2 (F j)) (x : Pt I) (i : I) :
    fderiv ℝ (point F) x (unitDir i) = jacColumn F i x := by
  have h : HasFDerivAt (point F) (fderiv ℝ (point F) x) (axis x i 0) := by
    rw [axis_zero]
    exact ((point_contDiff hF).differentiable le_rfl _).hasFDerivAt
  exact (h.comp_hasDerivAt _ (unit_deriv x i)).unique (point_deriv hF x i)

omit [Fintype I] in
theorem unit_value (i j : I) : unitDir i j = if j = i then 1 else 0 := rfl

theorem unit_expansion (v : Pt I) : ∑ i, v i • unitDir i = v := by
  funext j
  simp [sum_apply,unitDir]

theorem derivative_action (hF : ∀ j, Poly 2 (F j)) (x v : Pt I) (a : I) :
    fderiv ℝ (point F) x v a = ∑ i, jac F a i x * v i := by
  calc
    _ = fderiv ℝ (point F) x (∑ i, v i • unitDir i) a := by rw [unit_expansion]
    _ = _ := by
      simp only [map_sum,map_smul,derivative_column hF,sum_apply,Pi.smul_apply,smul_eq_mul,
        jacColumn,mul_comm (v _)]

theorem derivative_left (g : Geometry F A Z) (x v : Pt I) (i : I) :
    ∑ a, A i a x * fderiv ℝ (point F) x v a = Z x * v i := by
  simp only [derivative_action g.shape,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,g.left]
  simp

theorem derivative_equiv (g : Geometry F A Z) (hz : Z x ≠ 0) :
    ∃ e : Pt I ≃L[ℝ] Pt I, HasStrictFDerivAt (point F) (e : Pt I →L[ℝ] Pt I) x := by
  let L := fderiv ℝ (point F) x
  have hi : Function.Injective L := by
    intro v w he
    funext i
    apply mul_left_cancel₀ hz
    rw [← derivative_left g x v i,← derivative_left g x w i]
    exact sum_congr rfl fun a _ => congrArg (A i a x * ·) (congrFun he a)
  have hs : Function.Surjective L :=
    LinearMap.injective_iff_surjective (f := L.toLinearMap) |>.mp hi
  let e : Pt I ≃L[ℝ] Pt I := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs)
  exact ⟨e,(point_contDiff g.shape).hasStrictFDerivAt le_rfl⟩

theorem chart (g : Geometry F A Z) (hz : Z x ≠ 0) :
    ∃ G : Pt I → Pt I, DifferentiableAt ℝ G (point F x) ∧ G (point F x) = x ∧
      (∀ᶠ y in 𝓝 x, G (point F y) = y) ∧ (∀ᶠ z in 𝓝 (point F x), point F (G z) = z) := by
  obtain ⟨e,h⟩ := derivative_equiv g hz
  exact ⟨h.localInverse _ _ _,h.to_localInverse.hasFDerivAt.differentiableAt,
    h.localInverse_apply_image,h.eventually_left_inverse,h.eventually_right_inverse⟩

theorem represent (g : Geometry F A Z) (hz : Z x ≠ 0)
    (hu : ∀ j, DifferentiableAt ℝ (u j) x) : ∃ U, Represents F u U x := by
  obtain ⟨G,hG,hx,hl,_⟩ := chart g hz
  refine ⟨fun j => u j ∘ G,fun j => ?_,fun j => ?_⟩
  · exact DifferentiableAt.comp _ (by rw [hx]; exact hu j) hG
  · exact hl.mono fun y hy => by simp only [Function.comp_apply,hy]

theorem transport_representation (g : Geometry F A Z) (hz : Z x ≠ 0)
    (hu : ∀ j, Poly 2 (u j)) (δ : Side I → ℝ) (c : Index I n → ℝ) :
    ∃ U, Represents F (transport F Z u δ c) U x := by
  apply represent g hz
  intro j
  have hp := poly_apply (poly_jac g.shape) (poly_delta δ c) j
  unfold transport push
  simp only [div_eq_mul_inv]
  exact ((poly_contDiff (hu j)).differentiable le_rfl x).add
    (((poly_contDiff hp).differentiable le_rfl x).mul
      (((poly_contDiff g.determinant).differentiable le_rfl x).inv hz))

end Kasumi.Simplex

#print axioms Kasumi.Simplex.mon_contDiff
#print axioms Kasumi.Simplex.poly_contDiff
#print axioms Kasumi.Simplex.point_contDiff
#print axioms Kasumi.Simplex.derivative_column
#print axioms Kasumi.Simplex.unit_value
#print axioms Kasumi.Simplex.unit_expansion
#print axioms Kasumi.Simplex.derivative_action
#print axioms Kasumi.Simplex.derivative_left
#print axioms Kasumi.Simplex.derivative_equiv
#print axioms Kasumi.Simplex.chart
#print axioms Kasumi.Simplex.represent
#print axioms Kasumi.Simplex.transport_representation
