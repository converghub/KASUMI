import SimplexPlane

/-! Signed cofactors of a quadratic tetrahedron. Each adjugate column
is the cross product of two gradients. The derivatives of each pair
of mixed terms cancel exactly. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

abbrev Space := Fin 3
def crossGrad (F : Field Space) (b c : Space) : Field Space :=
  ![minor F b c 1 2,minor F b c 2 0,minor F b c 0 1]

def adj3 (F : Field Space) (i a : Space) :=
  ![crossGrad F 1 2,crossGrad F 2 0,crossGrad F 0 1] a i

def det3 (F : Field Space) (x : Pt Space) := ∑ a, adj3 F 0 a x * jac F a 0 x

variable {F : Field Space}

theorem cofactor3_degree (hF : ∀ a, Poly 2 (F a)) (i j : Space) :
    Poly 2 (adj3 F i j) := by
  fin_cases i <;> fin_cases j <;> exact poly_minor hF _ _ _ _

theorem det3_degree (hF : ∀ a, Poly 2 (F a)) : Poly 3 (det3 F) :=
  poly_sum univ (p := fun a x => adj3 F 0 a x * jac F a 0 x)
    (fun a _ => poly_mul (cofactor3_degree hF 0 a) (poly_jac hF a 0))

set_option maxHeartbeats 900000 in
theorem cofactor3_left (F : Field Space) (i j : Space) (x : Pt Space) :
    ∑ a, adj3 F i a x * jac F a j x = if i = j then det3 F x else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [det3,Fin.sum_univ_three,adj3,crossGrad,minor] <;> ring

set_option maxHeartbeats 900000 in
theorem cofactor3_right (F : Field Space) (a b : Space) (x : Pt Space) :
    ∑ i, jac F a i x * adj3 F i b x = if a = b then det3 F x else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [det3,Fin.sum_univ_three,adj3,crossGrad,minor] <;> ring

theorem D_minor (hF : ∀ a, Poly 2 (F a)) (b c i j k : Space) (x : Pt Space) :
    D i (minor F b c j k) x =
      (D i (D j (F b)) x * D k (F c) x + D j (F b) x * D i (D k (F c)) x) -
      (D i (D j (F c)) x * D k (F b) x + D j (F c) x * D i (D k (F b)) x) := by
  have h := poly_jac hF
  unfold minor
  rw [D_sub (poly_mul (h b j) (h c k)) (poly_mul (h c j) (h b k)),
    D_mul (h b j) (h c k),D_mul (h c j) (h b k)]
  rfl

theorem div_cross (hF : ∀ a, Poly 2 (F a)) (b c : Space) (x : Pt Space) :
    divergence (crossGrad F b c) x = 0 := by
  simp [divergence,Fin.sum_univ_three,crossGrad,D_minor hF,
    mixed (hF _) 1 0,mixed (hF _) 2 0,mixed (hF _) 2 1]
  ring

theorem cofactor3_columns (hF : ∀ a, Poly 2 (F a)) (a : Space) (x : Pt Space) :
    ∑ i, D i (adj3 F i a) x = 0 := by
  fin_cases a
  · exact div_cross hF 1 2 x
  · exact div_cross hF 2 0 x
  · exact div_cross hF 0 1 x

theorem geometry3 (hF : ∀ a, Poly 2 (F a)) : Geometry F (adj3 F) (det3 F) :=
  ⟨hF,cofactor3_degree hF,det3_degree hF,cofactor3_left F,cofactor3_right F,
    cofactor3_columns hF⟩

end Kasumi.Simplex

#print axioms Kasumi.Simplex.cofactor3_degree
#print axioms Kasumi.Simplex.det3_degree
#print axioms Kasumi.Simplex.cofactor3_left
#print axioms Kasumi.Simplex.cofactor3_right
#print axioms Kasumi.Simplex.D_minor
#print axioms Kasumi.Simplex.div_cross
#print axioms Kasumi.Simplex.cofactor3_columns
#print axioms Kasumi.Simplex.geometry3
