import SimplexTangents

/-! Outward face orientation from a single inward derivative. The
chosen permutation puts the opposite vertex last. Reversing the order
of the two tangents in 3D changes the computed sign and the vector area
together. No information about the size of the velocity is used. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

open Matrix
open scoped Matrix

def area2 (J : Matrix Plane Plane ℝ) (w : Pt Plane) :=
  w 0 * J 1 0 - w 1 * J 0 0

def area3 (J : Matrix Space Space ℝ) (w : Pt Space) :=
  w 0 * (J 1 0 * J 2 1 - J 2 0 * J 1 1) +
  w 1 * (J 2 0 * J 0 1 - J 0 0 * J 2 1) +
  w 2 * (J 0 0 * J 1 1 - J 1 0 * J 0 1)

def test2 (F : Field Plane) (e : Labels Plane) :=
  area2 (localJac F e (knot none)) (inward F e 1)

def test3 (F : Field Space) (e : Labels Space) :=
  area3 (localJac F e (knot none)) (inward F e 2)

def sense (t : ℝ) := if 0 < t then (-1 : ℝ) else 1

theorem normal_relabel {F : Field I} {A : Tensor I} {σ : ℝ} (h : Density F A σ)
    (e : Labels I) (f : Side I) (x : Pt I) (u : Field I) :
    normal (applyMatrix A u) (e f) (remap e x) =
    σ * (labelMatrix e).det * incrementDet (localJac F e x) (point u (remap e x)) (conormal f) := by
  rw [normal_dot]
  change conormal (e f) ⬝ᵥ arrayAt A (remap e x) *ᵥ point u (remap e x) = _
  rw [← h]
  have h₀ : vecMulVec (0 : Pt I) (conormal f) = 0 := by
    exact Matrix.ext fun a b => zero_mul _
  have hz (M : Matrix I I ℝ) : incrementDet M 0 (conormal f) = 0 := by simp [incrementDet,h₀]
  have hp := determinant_pair
    (M := localJac F e x) (N := matrixJ F (remap e x)) (e := e) (z := 0) (f := f)
    (by simp [localJac,h₀]) (point u (remap e x))
  rw [zero_add,hz,sub_zero] at hp
  rw [← hp]
  rcases labels_sign e with he|he <;> rw [he] <;> ring

theorem area_increment2 (J : Matrix Plane Plane ℝ) (w : Pt Plane) :
    incrementDet J w (conormal (some 1)) = area2 J w := by
  simp [incrementDet,vecMulVec_apply,det_fin_two,conormal,baryGrad,area2]
  ring

theorem area_increment3 (J : Matrix Space Space ℝ) (w : Pt Space) :
    incrementDet J w (conormal (some 2)) = -area3 J w := by
  simp [incrementDet,vecMulVec_apply,det_fin_three,conormal,baryGrad,area3,
    show (2 : Space) ≠ 1 by decide]
  ring

theorem matrix_det2 (F : Field Plane) (x : Pt Plane) :
    (matrixJ F x).det = det2 F x := by
  simp [matrixJ,det_fin_two,det2,minor]
  ring

theorem matrix_det3 (F : Field Space) (x : Pt Space) :
    (matrixJ F x).det = det3 F x := by
  simp [matrixJ,det_fin_three,det3,adj3,crossGrad,minor,Fin.sum_univ_three]
  ring

theorem test2_det {F : Field Plane} (hF : ∀ i, Poly 2 (F i)) (e : Labels Plane) :
    test2 F e = -(det2 F (knot (e none)) * (labelMatrix e).det) := by
  have ht (J : Matrix Plane Plane ℝ) : area2 J (Jᵀ 1) = -J.det := by
    simp [area2,det_fin_two]
    ring
  rw [test2,inward_column hF,ht,localJac,det_mul,remap_knot,matrix_det2]

theorem test3_det {F : Field Space} (hF : ∀ i, Poly 2 (F i)) (e : Labels Space) :
    test3 F e = det3 F (knot (e none)) * (labelMatrix e).det := by
  have ht (J : Matrix Space Space ℝ) : area3 J (Jᵀ 2) = J.det := by
    simp [area3,det_fin_three]
    ring
  rw [test3,inward_column hF,ht,localJac,det_mul,remap_knot,matrix_det3]

theorem sense2 {F : Field Plane} {σ : ℝ} (hF : ∀ i, Poly 2 (F i)) (e : Labels Plane)
    (hs : σ = 1 ∨ σ = -1) (hp : 0 < σ * det2 F (knot (e none))) :
    test2 F e ≠ 0 ∧ sense (test2 F e) = σ * (labelMatrix e).det := by
  rw [test2_det hF,sense]
  rcases hs with h|h <;> rcases labels_sign e with h'|h' <;>
    rw [h] at hp ⊢ <;> rw [h'] <;> split <;> constructor <;>
    linarith

theorem sense3 {F : Field Space} {σ : ℝ} (hF : ∀ i, Poly 2 (F i)) (e : Labels Space)
    (hs : σ = 1 ∨ σ = -1) (hp : 0 < σ * det3 F (knot (e none))) :
    test3 F e ≠ 0 ∧ sense (test3 F e) = -(σ * (labelMatrix e).det) := by
  rw [test3_det hF,sense]
  rcases hs with h|h <;> rcases labels_sign e with h'|h' <;>
    rw [h] at hp ⊢ <;> rw [h'] <;> split <;> constructor <;>
    linarith

theorem outward2 {F : Field Plane} {σ : ℝ} (hF : ∀ i, Poly 2 (F i)) (e : Labels Plane)
    (hs : σ = 1 ∨ σ = -1) (hp : 0 < σ * det2 F (knot (e none))) (x : Pt Plane) (u : Field Plane) :
    normal (applyMatrix (fun i j y => σ * adj2 F i j y) u) (e (some 1)) (remap e x) =
      sense (test2 F e) * area2 (localJac F e x) (point u (remap e x)) := by
  rw [normal_relabel (density2 _ _),area_increment2,(sense2 hF e hs hp).2]

theorem outward3 {F : Field Space} {σ : ℝ} (hF : ∀ i, Poly 2 (F i)) (e : Labels Space)
    (hs : σ = 1 ∨ σ = -1) (hp : 0 < σ * det3 F (knot (e none))) (x : Pt Space) (u : Field Space) :
    normal (applyMatrix (fun i j y => σ * adj3 F i j y) u) (e (some 2)) (remap e x) =
      sense (test3 F e) * area3 (localJac F e x) (point u (remap e x)) := by
  rw [normal_relabel (density3 _ _),area_increment3,(sense3 hF e hs hp).2]
  ring

theorem sense_pair2 {F G : Field Plane} {σ τ : ℝ} (e h : Labels Plane)
    (hF : ∀ i, Poly 2 (F i)) (hG : ∀ i, Poly 2 (G i))
    (hs : σ = 1 ∨ σ = -1) (ht : τ = 1 ∨ τ = -1)
    (hp : 0 < σ * det2 F (knot (e none))) (hq : 0 < τ * det2 G (knot (h none))) :
    Opposed (e.symm.trans h) σ τ ↔ sense (test2 F e) = -sense (test2 G h) := by
  rw [opposite_labels,(sense2 hF e hs hp).2,(sense2 hG h ht hq).2]

theorem sense_pair3 {F G : Field Space} {σ τ : ℝ} (e h : Labels Space)
    (hF : ∀ i, Poly 2 (F i)) (hG : ∀ i, Poly 2 (G i))
    (hs : σ = 1 ∨ σ = -1) (ht : τ = 1 ∨ τ = -1)
    (hp : 0 < σ * det3 F (knot (e none))) (hq : 0 < τ * det3 G (knot (h none))) :
    Opposed (e.symm.trans h) σ τ ↔ sense (test3 F e) = -sense (test3 G h) := by
  rw [opposite_labels,(sense3 hF e hs hp).2,(sense3 hG h ht hq).2,neg_neg,neg_eq_iff_eq_neg]

end Kasumi.Simplex

#print axioms Kasumi.Simplex.normal_relabel
#print axioms Kasumi.Simplex.area_increment2
#print axioms Kasumi.Simplex.area_increment3
#print axioms Kasumi.Simplex.matrix_det2
#print axioms Kasumi.Simplex.matrix_det3
#print axioms Kasumi.Simplex.test2_det
#print axioms Kasumi.Simplex.test3_det
#print axioms Kasumi.Simplex.sense2
#print axioms Kasumi.Simplex.sense3
#print axioms Kasumi.Simplex.outward2
#print axioms Kasumi.Simplex.outward3
#print axioms Kasumi.Simplex.sense_pair2
#print axioms Kasumi.Simplex.sense_pair3
