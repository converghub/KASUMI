import SimplexRelabel
import SimplexCorner

/-! Evaluation of a quadratic element along ordered edges. This computes
the column directed from the origin to a vertex, including the special
column pointing into a cell at the first vertex of a face. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

open Matrix
open scoped Matrix

variable {F : Field I}

def localJac (F : Field I) (e : Labels I) (x : Pt I) :=
  matrixJ F (remap e x) * labelMatrix e

def edgeControl (F : Field I) (r s : Side I) (i : I) :=
  4 * F i (middle r s) - F i (knot r) - F i (knot s)

def inward (F : Field I) (e : Labels I) (j i : I) :=
  4 * F i (middle (e none) (e (some j))) - 3 * F i (knot (e none)) - F i (knot (e (some j)))

theorem affine_midpoint {p : Scalar I} (hp : Poly 1 p) (x y : Pt I) :
    p (midpoint ℝ x y) = (p x + p y)/2 := by
  induction hp with
  | term a ha =>
    rcases linear_monomial a ha with h|⟨i,h⟩
    · rw [h]
      norm_num
    · rw [h]; exact midpoint_value x y i
  | add _ _ h₁ h₂ => simp only [h₁,h₂]; ring
  | scale _ _ h => simp only [h]; ring

theorem edge_derivative {p : Scalar I} (hp : Poly 2 p) (x y : Pt I) :
    ∑ i, D i p x * (y i - x i) = 4*p (midpoint ℝ x y) - 3*p x - p y := by
  have h (i : I) : D i p (midpoint ℝ x (midpoint ℝ x y)) *
      (midpoint ℝ x y i - x i) =
      (D i p x * (y i - x i) + D i p (midpoint ℝ x y) * (y i - x i)) / 4 := by
    rw [affine_midpoint (poly_D hp i),midpoint_value]
    ring
  have he := secant hp x (midpoint ℝ x y)
  simp only [h,div_eq_mul_inv,← sum_mul,sum_add_distrib,secant hp x y] at he
  linarith

theorem edge_at_knot (hF : ∀ i, Poly 2 (F i)) (r s : Side I) (i : I) :
    (matrixJ F (knot r) *ᵥ (knot s - knot r)) i =
      edgeControl F r s i - 2*F i (knot r) := by
  change (∑ j, D j (F i) (knot r) * (knot s j - knot r j)) = _
  rw [edge_derivative (hF i),show midpoint ℝ (knot r) (knot s) = middle r s from
    funext fun j => midpoint_value _ _ j,edgeControl]
  ring

theorem local_column (hF : ∀ i, Poly 2 (F i)) (e : Labels I) (r : Side I) (i j : I) :
    localJac F e (knot r) i j = edgeControl F (e r) (e (some j)) i -
      edgeControl F (e r) (e none) i := by
  rw [localJac,remap_knot]
  change (matrixJ F (knot (e r)) *ᵥ (labelMatrix e)ᵀ j) i = _
  rw [label_column,show knot (e (some j)) - knot (e none) =
    knot (e (some j)) - knot (e r) - (knot (e none) - knot (e r)) by abel,
    mulVec_sub,Pi.sub_apply,edge_at_knot hF,edge_at_knot hF]
  ring

theorem inward_column (hF : ∀ i, Poly 2 (F i)) (e : Labels I) (j : I) :
    inward F e j = (localJac F e (knot none))ᵀ j := by
  funext i
  rw [transpose_apply,local_column hF]
  have h : middle (e none) (e none) = knot (e none) := by funext a; rw [middle]; ring
  rw [inward,edgeControl,edgeControl,h]
  ring

theorem local_affine (hF : ∀ i, Poly 2 (F i)) (e : Labels I) (x : Pt I) (i j : I) :
    localJac F e x i j = ∑ r, bary r x * localJac F e (knot r) i j := by
  have he (k : I) : jac F i k (remap e x) = ∑ r, bary r x * jac F i k (remap e (knot r)) := by
    rw [jac_corner hF i k (remap e x),← Equiv.sum_comp e]
    simp only [mapped_bary,remap_knot]
  simp only [localJac,matrixJ,mul_apply,of_apply,he,sum_mul,mul_sum,mul_assoc]
  exact sum_comm

end Kasumi.Simplex

#print axioms Kasumi.Simplex.affine_midpoint
#print axioms Kasumi.Simplex.edge_derivative
#print axioms Kasumi.Simplex.edge_at_knot
#print axioms Kasumi.Simplex.local_column
#print axioms Kasumi.Simplex.inward_column
#print axioms Kasumi.Simplex.local_affine
