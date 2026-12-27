import SimplexDensity

/-! The affine map induced by a permutation of the simplex vertices
has an integer linear part and an integer inverse. Its determinant is
exactly a sign. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

open Matrix
open scoped Matrix

theorem remap_knot (e : Labels I) (f : Side I) : remap e (knot f) = knot (e f) := by
  funext i
  simp only [remap,bary_knot,knot,e.symm_apply_eq]

omit [DecidableEq I] in
theorem remap_inverse (e : Labels I) (x : Pt I) : remap e.symm (remap e x) = x :=
  funext fun j => mapped_bary e x (some j)

theorem labels_inverse (e : Labels I) : labelMatrix e.symm * labelMatrix e = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  let v : Pt I := Pi.single i 1
  have h := remap_inverse e (0+v)
  rw [remap_shift e,remap_shift e.symm,remap_inverse,zero_add,zero_add,mulVec_mulVec] at h
  rw [one_mulVec]
  exact h

theorem labels_compose (e h : Labels I) : labelMatrix (e.trans h) = labelMatrix h * labelMatrix e := by
  have he (x : Pt I) : remap (e.trans h) x = remap h (remap e x) :=
    funext fun j => (remap_bary e x (h.symm (some j))).symm
  apply Matrix.ext_of_mulVec_single
  intro i
  have ht := he (0 + (Pi.single i 1 : Pt I))
  rw [remap_shift e,remap_shift h,remap_shift (e.trans h),he,mulVec_mulVec] at ht
  exact add_left_cancel ht

def integerLabels (e : Labels I) := Matrix.of fun i => gradInt (e.symm (some i))

theorem labels_int (e : Labels I) : ((integerLabels e).det : ℝ) = (labelMatrix e).det := by
  have he : (Int.castRingHom ℝ).mapMatrix (integerLabels e) = labelMatrix e :=
    Matrix.ext fun i j => gradInt_cast (e.symm (some i)) j
  exact ((Int.castRingHom ℝ).map_det _).trans (congrArg Matrix.det he)

theorem labels_sign (e : Labels I) : (labelMatrix e).det = 1 ∨ (labelMatrix e).det = -1 := by
  have hd : ((integerLabels e).det : ℝ) * ((integerLabels e.symm).det : ℝ) = 1 := by
    rw [labels_int,labels_int,mul_comm,← det_mul,labels_inverse,det_one]
  have h : (integerLabels e).det * (integerLabels e.symm).det = 1 := by exact_mod_cast hd
  rw [← labels_int]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h with h₁ | h₁ <;> simp [h₁]

theorem opposite_labels (e h : Labels I) (σ τ : ℝ) :
    Opposed (e.symm.trans h) σ τ ↔ σ * (labelMatrix e).det = -(τ * (labelMatrix h).det) := by
  have hi : (labelMatrix e.symm).det = (labelMatrix e).det := by
    have he : (labelMatrix e.symm).det * (labelMatrix e).det = 1 := by
      rw [← det_mul,labels_inverse,det_one]
    rcases labels_sign e with h₁|h₁ <;> rw [h₁] at he ⊢ <;> linarith
  rw [Opposed,labels_compose,det_mul,hi]
  rcases labels_sign h with h₁|h₁ <;> simp [h₁]

theorem label_column (e : Labels I) (j : I) :
    (labelMatrix e)ᵀ j = knot (e (some j)) - knot (e none) := by
  have h : knot (some j) = (Pi.single j 1 : Pt I) := by funext i; simp [knot,Pi.single_apply]
  have he := remap_shift e (knot none) (knot (some j))
  have hz : knot (none : Side I) = 0 := by funext i; simp [knot]
  rw [show knot none + knot (some j) = knot (some j) from by rw [hz,zero_add],
    remap_knot,remap_knot,h,mulVec_single_one] at he
  rw [he,add_sub_cancel_left]

end Kasumi.Simplex

#print axioms Kasumi.Simplex.remap_knot
#print axioms Kasumi.Simplex.remap_inverse
#print axioms Kasumi.Simplex.labels_inverse
#print axioms Kasumi.Simplex.labels_compose
#print axioms Kasumi.Simplex.labels_int
#print axioms Kasumi.Simplex.labels_sign
#print axioms Kasumi.Simplex.opposite_labels
#print axioms Kasumi.Simplex.label_column
