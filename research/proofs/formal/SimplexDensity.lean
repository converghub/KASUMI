import SimplexTangential

/-! A signed Piola normal is a rank-one increment of the determinant.
Consequently a matching P2 face has opposite transported traces whenever
the orientation signs, corrected by the vertex permutation, are opposite. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

open Matrix
open scoped Matrix

def arrayAt (A : Tensor I) (x : Pt I) := Matrix.of fun i j => A i j x
def incrementDet (M : Matrix I I ℝ) (u n : Pt I) :=
  (M + vecMulVec u n).det - M.det

def Density (F : Field I) (A : Tensor I) (σ : ℝ) :=
  ∀ x u n, σ * incrementDet (matrixJ F x) u n = n ⬝ᵥ arrayAt A x *ᵥ u

def Opposed (e : Labels I) (σ τ : ℝ) := σ * (labelMatrix e).det = -τ

theorem density2 (F : Field Plane) (σ : ℝ) :
    Density F (fun i j x => σ * adj2 F i j x) σ := by
  intro x u n
  simp [incrementDet,vecMulVec_apply,det_fin_two,matrixJ,dotProduct,arrayAt,mulVec,adj2,Fin.sum_univ_two]
  ring

set_option maxHeartbeats 1500000 in
theorem density3 (F : Field Space) (σ : ℝ) :
    Density F (fun i j x => σ * adj3 F i j x) σ := by
  intro x u n
  simp [incrementDet,vecMulVec_apply,det_fin_three,matrixJ,dotProduct,arrayAt,mulVec,adj3,crossGrad,minor,
    Fin.sum_univ_three]
  ring

omit [DecidableEq I] in
theorem rank_compose (u n : Pt I) (L : Matrix I I ℝ) :
    vecMulVec u n * L = vecMulVec u (n ᵥ* L) := by
  refine Matrix.ext fun i j => ?_
  simp only [mul_apply,vecMulVec_apply,vecMul,dotProduct,mul_assoc,mul_sum]

omit [Fintype I] [DecidableEq I] in
theorem rank_plus (u z n : Pt I) :
    vecMulVec u n + vecMulVec z n = vecMulVec (u+z) n :=
  Matrix.ext fun i j => (add_mul (u i) (z i) (n j)).symm

variable {F G u v : Field I} {A B : Tensor I} {σ τ : ℝ}
  {x : Pt I} {e : Labels I} {f : Side I}

theorem determinant_pair {M N : Matrix I I ℝ} {z : Pt I}
    (h : N * labelMatrix e = M + vecMulVec z (conormal f)) (w : Pt I) :
    incrementDet N w (conormal (e f)) * (labelMatrix e).det =
      incrementDet M (z+w) (conormal f) - incrementDet M z (conormal f) := by
  rw [incrementDet,sub_mul,← det_mul,← det_mul,add_mul,h,rank_compose,conormal_labels,
    add_assoc,rank_plus]
  unfold incrementDet
  ring

theorem density_pair (hF : ∀ i, Poly 2 (F i)) (hG : ∀ i, Poly 2 (G i))
    (hA : Density F A σ) (hB : Density G B τ) (hs : Opposed e σ τ)
    (hc : Contact e f F G) (hx : OnFace f x) (w : Pt I) :
    conormal f ⬝ᵥ arrayAt A x *ᵥ w +
      conormal (e f) ⬝ᵥ arrayAt B (remap e x) *ᵥ w = 0 := by
  obtain ⟨z,h⟩ := contact_rank hF hG hc hx
  have he := congrArg (σ * ·) (determinant_pair h w)
  change σ * (_ * _) = σ * (_ - _) at he
  rw [mul_left_comm _ _ (labelMatrix e).det] at he
  unfold Opposed at hs
  rw [hs,mul_comm _ (-τ),neg_mul,mul_sub,hB,hA,hA,mulVec_add,dotProduct_add] at he
  linarith

theorem contact_normal (hF : ∀ i, Poly 2 (F i)) (hG : ∀ i, Poly 2 (G i))
    (hA : Density F A σ) (hB : Density G B τ) (hs : Opposed e σ τ)
    (hc : Contact e f F G) (hv : Contact e f u v) (hx : OnFace f x) :
    normal (applyMatrix A u) f x +
      normal (applyMatrix B v) (e f) (remap e x) = 0 := by
  rw [normal_dot,normal_dot]
  change conormal f ⬝ᵥ arrayAt A x *ᵥ point u x +
    conormal (e f) ⬝ᵥ arrayAt B (remap e x) *ᵥ point v (remap e x) = 0
  rw [contact_point hv hx]
  exact density_pair hF hG hA hB hs hc hx _

end Kasumi.Simplex

#print axioms Kasumi.Simplex.density2
#print axioms Kasumi.Simplex.density3
#print axioms Kasumi.Simplex.rank_compose
#print axioms Kasumi.Simplex.rank_plus
#print axioms Kasumi.Simplex.determinant_pair
#print axioms Kasumi.Simplex.density_pair
#print axioms Kasumi.Simplex.contact_normal
