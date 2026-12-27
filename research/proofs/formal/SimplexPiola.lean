import SimplexBalance
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! Polynomial geometry. J has physical rows and reference columns. The
two signed polynomial arrays A and Z stand for s adj(J) and s det(J).
Take the orientation s for which Z is positive on the reference simplex. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Tensor (I : Type) := I → I → Scalar I
def jac (F : Field I) (a i : I) := D i (F a)
def point (F : Field I) (x : Pt I) (i : I) := F i x
def applyMatrix (A : Tensor I) (u : Field I) (i : I) (x : Pt I) := ∑ j, A i j x * u j x
def weighted (A : Tensor I) (u : Field I) (x : Pt I) := ∑ i, ∑ j, A i j x * D i (u j) x
def geomDiv (A : Tensor I) (Z : Scalar I) (u : Field I) (x : Pt I) := weighted A u x / Z x

structure Geometry (F : Field I) (A : Tensor I) (Z : Scalar I) : Prop where
  shape : ∀ a, Poly 2 (F a)
  adjugate : ∀ i j, Poly (Fintype.card I - 1) (A i j)
  determinant : Poly (Fintype.card I) Z
  left : ∀ i j x, ∑ a, A i a x * jac F a j x = if i = j then Z x else 0
  right : ∀ a b x, ∑ i, jac F a i x * A i b x = if a = b then Z x else 0
  columns : ∀ a x, ∑ i, D i (A i a) x = 0

variable {F u v : Field I} {A B : Tensor I} {Z : Scalar I} {x : Pt I} {n m : ℕ}

theorem orient (g : Geometry F A Z) (s : ℝ) :
    Geometry F (fun i a x => s * A i a x) (fun x => s * Z x) := by
  refine ⟨g.shape,fun i j => (g.adjugate i j).scale s,g.determinant.scale s,?_,?_,?_⟩
  · intro i j y
    simp only [mul_assoc,← mul_sum,g.left]
    split <;> simp
  · intro a b y
    simp only [mul_left_comm (jac F _ _ _) s,← mul_sum,g.right]
    split <;> simp
  · intro a y
    simp only [D_scale (g.adjugate _ _),← mul_sum,g.columns,mul_zero]

theorem poly_jac (hF : ∀ a, Poly 2 (F a)) (a i : I) : Poly 1 (jac F a i) :=
  poly_D (hF a) i

omit [DecidableEq I] in
theorem poly_apply (hA : ∀ i j, Poly m (A i j)) (hu : ∀ j, Poly n (u j)) (i : I) :
    Poly (m+n) (applyMatrix A u i) :=
  poly_sum _ (p := fun j x => A i j x * u j x) (fun j _ => poly_mul (hA i j) (hu j))

theorem poly_pull [Nonempty I] (g : Geometry F A Z) (hu : ∀ j, Poly 2 (u j)) (i : I) :
    Poly (Fintype.card I + 1) (applyMatrix A u i) := by
  have hd : 0 < Fintype.card I := Fintype.card_pos
  exact poly_mono (poly_apply g.adjugate hu i) (by omega)

def SmoothAt (u : Field I) (x : Pt I) := ∀ i j, HasD i (u j) (D i (u j) x) x

theorem piola (g : Geometry F A Z) (hu : SmoothAt u x) :
    divergence (applyMatrix A u) x = weighted A u x := by
  have he (i : I) : D i (applyMatrix A u i) x =
      ∑ j, (D i (A i j) x * u j x + A i j x * D i (u j) x) :=
    (hasD_sum _ (p := fun j y => A i j y * u j y) (b := fun j =>
      D i (A i j) x * u j x + A i j x * D i (u j) x)
      (fun j _ => (regular (g.adjugate i j) i x).times (hu i j))).der
  simp only [divergence,he,sum_add_distrib,weighted]
  rw [sum_comm (f := fun i j => D i (A i j) x * u j x)]
  simp only [← sum_mul,g.columns,zero_mul,sum_const_zero,zero_add]

theorem poly_piola (g : Geometry F A Z) (hu : ∀ j, Poly n (u j)) :
    divergence (applyMatrix A u) = weighted A u :=
  funext fun x => piola g (fun i j => regular (hu j) i x)

theorem poly_weighted [Nonempty I] (g : Geometry F A Z) (hu : ∀ j, Poly 2 (u j)) :
    Poly (Fintype.card I) (weighted A u) := by
  rw [← poly_piola g hu]
  exact poly_divergence (poly_pull g hu)

theorem apply_jac (g : Geometry F A Z) (v : Field I) (i : I) (x : Pt I) :
    applyMatrix A (applyMatrix (jac F) v) i x = Z x * v i x := by
  simp only [applyMatrix,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,g.left]
  simp

theorem weighted_div (hz : Z x ≠ 0) (A : Tensor I) (u : Field I) :
    Z x * geomDiv A Z u x = weighted A u x := mul_div_cancel₀ _ hz

def push (F : Field I) (Z : Scalar I) (v : Field I) (j : I) (x : Pt I) :=
  applyMatrix (jac F) v j x / Z x

theorem pull_push (g : Geometry F A Z) (hz : Z x ≠ 0) (v : Field I) (i : I) :
    applyMatrix A (push F Z v) i x = v i x := by
  have h : applyMatrix A (push F Z v) i x =
      applyMatrix A (applyMatrix (jac F) v) i x / Z x := by
    simp only [applyMatrix,push,div_eq_mul_inv,← mul_assoc,← sum_mul]
  rw [h,apply_jac g]
  field_simp

theorem smooth_push (g : Geometry F A Z) (hz : Z x ≠ 0)
    (hv : ∀ i, Poly n (v i)) : SmoothAt (push F Z v) x := by
  intro i j
  have hn := regular (poly_apply (poly_jac g.shape) hv j) i x
  have hd := regular g.determinant i x
  have hq := HasDerivAt.div hn hd (by simpa only [axis_zero] using hz)
  unfold HasD D push
  rw [hq.deriv]
  exact hq

end Kasumi.Simplex

#print axioms Kasumi.Simplex.orient
#print axioms Kasumi.Simplex.poly_jac
#print axioms Kasumi.Simplex.poly_apply
#print axioms Kasumi.Simplex.poly_pull
#print axioms Kasumi.Simplex.piola
#print axioms Kasumi.Simplex.poly_piola
#print axioms Kasumi.Simplex.poly_weighted
#print axioms Kasumi.Simplex.apply_jac
#print axioms Kasumi.Simplex.weighted_div
#print axioms Kasumi.Simplex.pull_push
#print axioms Kasumi.Simplex.smooth_push
