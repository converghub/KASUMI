import SimplexRay

/-! Each sample and face has a velocity response. These are the columns
of the exact local linear lift after mapping to physical coordinates. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {n : ℕ} {α : Type} {F u : Field I} {Z : Scalar I} {x : Pt I}

def sampleMode (a : Index I n) := potential (lagrange a)

theorem sampleMode_poly (a : Index I n) : Poly n (sampleMode a) :=
  (potential_solves (poly_lagrange a)).1

theorem sampleMode_tri (a : Index I n) : tri (sampleMode a) = lagrange a :=
  (potential_solves (poly_lagrange a)).2

theorem expansion_modes (hn : n ≠ 0) (c : Index I n → ℝ) :
    expansion c = fun x => ∑ a, assembled c a * sampleMode a x := by
  have h (a : Index I n) (_ : a ∈ univ) := (sampleMode_poly a).scale (assembled c a)
  apply tri_inj (poly_expansion c) (poly_sum univ h)
  rw [tri_sum univ h]
  simp only [tri_scale (sampleMode_poly _),sampleMode_tri,assembled_eq]
  exact (reconstruct hn (poly_tri (poly_expansion c))).symm

theorem bubble_sum (s : Finset α) {p : α → Scalar I} (hp : ∀ i ∈ s, Poly n (p i)) :
    bubble (fun x => ∑ i ∈ s, p i x) = fun j x => ∑ i ∈ s, bubble (p i) j x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    funext j x
    simp only [sum_empty,bubble,(hasD_const _ _ _).der,H,mul_zero,sum_const_zero,sub_zero]
  | @insert a s ha ih =>
    have h (i) (hi : i ∈ s) := hp i (mem_insert_of_mem hi)
    simp only [sum_insert ha]
    rw [bubble_add (hp a (mem_insert_self _ _)) (poly_sum _ h),ih h]

theorem bubble_modes (hn : n ≠ 0) (c : Index I n → ℝ) :
    bubble (expansion c) = fun i x => ∑ a, assembled c a * bubble (sampleMode a) i x := by
  have h (a : Index I n) (_ : a ∈ univ) := (sampleMode_poly a).scale (assembled c a)
  rw [expansion_modes hn,bubble_sum univ h]
  simp only [bubble_scale (sampleMode_poly _)]

def sampleGain (F : Field I) (Z : Scalar I) (a : Index I n) := push F Z (bubble (sampleMode a))
def faceGain (F : Field I) (Z : Scalar I) (f : Side I) (i : I) (x : Pt I) :=
  fact (Fintype.card I-1) * push F Z (ray f) i x

theorem push_modes (F : Field I) (Z : Scalar I) [Fintype α]
    (b : α → ℝ) (w : α → Field I) (j : I) (x : Pt I) :
    push F Z (fun i y => ∑ a, b a * w a i y) j x = ∑ a, b a * push F Z (w a) j x := by
  simp only [push,applyMatrix,mul_sum,div_eq_mul_inv,mul_assoc,← sum_mul]
  rw [sum_comm (f := fun i a => jac F j i x * (b a * w a i x))]
  simp only [mul_left_comm (jac _ _ _ _) (b _),← mul_sum,mul_assoc]
  rw [sum_mul]
  simp only [mul_assoc]

theorem push_bubble (hn : n ≠ 0) (F : Field I) (Z : Scalar I)
    (c : Index I n → ℝ) (j : I) (x : Pt I) :
    push F Z (bubble (expansion c)) j x = ∑ a, assembled c a * sampleGain F Z a j x := by
  rw [bubble_modes hn,push_modes]
  rfl

theorem push_face (F : Field I) (Z : Scalar I) (δ : Side I → ℝ) (j : I) (x : Pt I) :
    push F Z (rt δ) j x = ∑ f, δ f * faceGain F Z f j x := by
  have he : rt δ = fun i y => ∑ f, (fact (Fintype.card I-1) * δ f) * ray f i y := by
    funext i y
    simp only [rt_columns,mul_assoc,← mul_sum]
  rw [he,push_modes]
  exact sum_congr rfl fun f _ => by rw [faceGain]; ring

theorem transport_modes (hn : n ≠ 0) (F u : Field I) (Z : Scalar I)
    (δ : Side I → ℝ) (c : Index I n → ℝ) (j : I) (x : Pt I) :
    transport F Z u δ c j x = u j x +
      ((∑ f, δ f * faceGain F Z f j x) + ∑ a, assembled c a * sampleGain F Z a j x) := by
  rw [transport,push_distributes,push_face,push_bubble hn]

end Kasumi.Simplex

#print axioms Kasumi.Simplex.sampleMode_poly
#print axioms Kasumi.Simplex.sampleMode_tri
#print axioms Kasumi.Simplex.expansion_modes
#print axioms Kasumi.Simplex.bubble_sum
#print axioms Kasumi.Simplex.bubble_modes
#print axioms Kasumi.Simplex.push_modes
#print axioms Kasumi.Simplex.push_bubble
#print axioms Kasumi.Simplex.push_face
#print axioms Kasumi.Simplex.transport_modes
