import SimplexCurved
import Mathlib.Data.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! Signed cofactors of a two-dimensional quadratic map. Both orientations
are admitted. Mixed polynomial derivatives give the differential cancellation. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

def minor {I : Type} [DecidableEq I] (F : Field I) (b c j k : I) (x : Pt I) :=
  jac F b j x * jac F c k x - jac F c j x * jac F b k x

theorem poly_minor {I : Type} [Fintype I] [DecidableEq I] {F : Field I}
    (hF : ∀ a, Poly 2 (F a)) (b c j k : I) : Poly 2 (minor F b c j k) :=
  poly_sub (poly_mul (poly_jac hF b j) (poly_jac hF c k))
    (poly_mul (poly_jac hF c j) (poly_jac hF b k))

theorem D_neg {I : Type} [Fintype I] [DecidableEq I] {p : Scalar I} {n : ℕ}
    (hp : Poly n p) (i : I) : D i (fun x => -p x) = fun x => -D i p x := by
  simpa only [neg_one_mul] using D_scale hp (-1) i

abbrev Plane := Fin 2
def det2 (F : Field Plane) := minor F 0 1 0 1
def adj2 (F : Field Plane) : Tensor Plane :=
  ![![jac F 1 1,fun x => -jac F 0 1 x],
    ![fun x => -jac F 1 0 x,jac F 0 0]]

variable {F : Field Plane}

theorem cofactor2_degree (hF : ∀ a, Poly 2 (F a)) (i j : Plane) :
    Poly 1 (adj2 F i j) := by
  fin_cases i <;> fin_cases j
  · exact poly_jac hF _ _
  · exact poly_neg (poly_jac hF _ _)
  · exact poly_neg (poly_jac hF _ _)
  · exact poly_jac hF _ _

theorem cofactor2_left (F : Field Plane) (i j : Plane) (x : Pt Plane) :
    ∑ a, adj2 F i a x * jac F a j x = if i = j then det2 F x else 0 := by
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two,adj2,det2,minor] <;> ring

theorem cofactor2_right (F : Field Plane) (a b : Plane) (x : Pt Plane) :
    ∑ i, jac F a i x * adj2 F i b x = if a = b then det2 F x else 0 := by
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two,adj2,det2,minor] <;> ring

theorem cofactor2_columns (hF : ∀ a, Poly 2 (F a)) (a : Plane) (x : Pt Plane) :
    ∑ i, D i (adj2 F i a) x = 0 := by
  fin_cases a <;> simp [Fin.sum_univ_two,adj2,D_neg (poly_jac hF _ _)]
  · rw [jac,jac,mixed (hF 1) 0 1]; ring
  · rw [jac,jac,mixed (hF 0) 0 1]; ring

theorem geometry2 (hF : ∀ a, Poly 2 (F a)) : Geometry F (adj2 F) (det2 F) :=
  ⟨hF, cofactor2_degree hF, poly_minor hF _ _ _ _,cofactor2_left F,
    cofactor2_right F,cofactor2_columns hF⟩

end Kasumi.Simplex

#print axioms Kasumi.Simplex.poly_minor
#print axioms Kasumi.Simplex.D_neg
#print axioms Kasumi.Simplex.cofactor2_degree
#print axioms Kasumi.Simplex.cofactor2_left
#print axioms Kasumi.Simplex.cofactor2_right
#print axioms Kasumi.Simplex.cofactor2_columns
#print axioms Kasumi.Simplex.geometry2
