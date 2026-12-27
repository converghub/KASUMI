import SimplexInteger

/-! Positive barycentric expansion of the determinant using the integer
mixed determinants. The bounds are for all points, not just the lattice. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

theorem mixed2_product {F : Field Plane} (hF : ∀ a, Poly 2 (F a)) (x : Pt Plane)
    (a b : Plane) :
    jac F a 0 x * jac F b 1 x =
      ∑ w : Word Plane, weight w x *
        (cornerJac F (w 0) a 0 * cornerJac F (w 1) b 1) := by
  simpa [Fin.prod_univ_two,cornerJac] using mixed_product hF ![a,b] x

theorem det2_expansion {F : Field Plane} (hF : ∀ a, Poly 2 (F a)) (x : Pt Plane) :
    det2 F x = ∑ w, weight w x * mixed2 (cornerJac F) w := by
  rw [det2,minor,mixed2_product hF x 0 1,mixed2_product hF x 1 0]
  simp only [mixed2,mul_sub,sum_sub_distrib]

theorem mixed3_product {F : Field Space} (hF : ∀ a, Poly 2 (F a)) (x : Pt Space)
    (a b c : Space) :
    jac F a 0 x * (jac F b 1 x * jac F c 2 x) =
      ∑ w : Word Space, weight w x *
        (cornerJac F (w 0) a 0 * (cornerJac F (w 1) b 1 * cornerJac F (w 2) c 2)) := by
  simpa [Fin.prod_univ_three,cornerJac,mul_assoc] using mixed_product hF ![a,b,c] x

theorem det3_expansion {F : Field Space} (hF : ∀ a, Poly 2 (F a)) (x : Pt Space) :
    det3 F x = ∑ w, weight w x * mixed3 (cornerJac F) w := by
  have hd : det3 F x =
      jac F 0 0 x * (jac F 1 1 x * jac F 2 2 x - jac F 2 1 x * jac F 1 2 x) +
      jac F 1 0 x * (jac F 2 1 x * jac F 0 2 x - jac F 0 1 x * jac F 2 2 x) +
      jac F 2 0 x * (jac F 0 1 x * jac F 1 2 x - jac F 1 1 x * jac F 0 2 x) := by
    simp [det3,Fin.sum_univ_three,adj3,crossGrad,minor]
    ring
  rw [hd]
  simp only [mixed3,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib,mixed3_product hF x]

def grouped {B : Type} [DecidableEq B] (h : (I → B) → ℤ) (w : I → B) : ℤ :=
  multiplicity w * ∑ v ∈ orbitWords w, h v

def coefficient (h : Word I → ℤ) (s : ℝ) (w : Word I) :=
  (grouped h w : ℝ) / (s ^ Fintype.card I * fact (Fintype.card I))

theorem grouped_real {h : Word I → ℤ} {g : Word I → ℝ} {s : ℝ}
    (he : ∀ w, (h w : ℝ) = s ^ Fintype.card I * g w) (w : Word I) :
    (grouped h w : ℝ) =
      (s ^ Fintype.card I * fact (Fintype.card I)) * orbitMean g w := by
  simp only [grouped,Int.cast_mul,Int.cast_natCast,Int.cast_sum,he,← mul_sum,
    mul_assoc,multiply_orbit]
  ring

theorem coefficient_eq {h : Word I → ℤ} {g : Word I → ℝ} {s : ℝ} (hs : 0 < s)
    (he : ∀ w, (h w : ℝ) = s ^ Fintype.card I * g w) (w : Word I) :
    coefficient h s w = orbitMean g w := by
  rw [coefficient,grouped_real he]
  field_simp [fact_nonzero]

theorem det2_integer {F : Field Plane} (hF : ∀ a, Poly 2 (F a))
    {s : ℝ} {J : Corners Plane ℤ} (hs : 0 < s) (hJ : Scaled F J s) (x : Pt Plane) :
    det2 F x = ∑ w, weight w x * coefficient (mixed2 J) s w := by
  have h (w : Word Plane) : ((mixed2 J w : ℤ) : ℝ) =
      s ^ Fintype.card Plane * mixed2 (cornerJac F) w := mixed2_cast hJ w
  rw [det2_expansion hF,← orbit_average]
  exact sum_congr rfl fun w _ => by rw [coefficient_eq hs h]

theorem det3_integer {F : Field Space} (hF : ∀ a, Poly 2 (F a))
    {s : ℝ} {J : Corners Space ℤ} (hs : 0 < s) (hJ : Scaled F J s) (x : Pt Space) :
    det3 F x = ∑ w, weight w x * coefficient (mixed3 J) s w := by
  have h (w : Word Space) : ((mixed3 J w : ℤ) : ℝ) =
      s ^ Fintype.card Space * mixed3 (cornerJac F) w := mixed3_cast hJ w
  rw [det3_expansion hF,← orbit_average]
  exact sum_congr rfl fun w _ => by rw [coefficient_eq hs h]

theorem grouped_invariant (h : Word I → ℤ) {w v : Word I} (hvw : v ∈ orbitWords w) :
    grouped h v = grouped h w := by
  unfold grouped multiplicity
  rw [orbit_same hvw]

theorem enclose {g : Word I → ℝ} {x : Pt I} {l u : ℝ} (hx : Inside x)
    (h : ∀ w, l ≤ g w ∧ g w ≤ u) :
    l ≤ ∑ w, weight w x * g w ∧ ∑ w, weight w x * g w ≤ u := by
  have hlo := sum_le_sum (s := univ) (fun w _ => mul_le_mul_of_nonneg_left
    (h w).1 (weight_nonneg hx w))
  have hhi := sum_le_sum (s := univ) (fun w _ => mul_le_mul_of_nonneg_left
    (h w).2 (weight_nonneg hx w))
  rw [← sum_mul,weight_sum,one_mul] at hlo hhi
  exact ⟨hlo,hhi⟩

end Kasumi.Simplex

#print axioms Kasumi.Simplex.mixed2_product
#print axioms Kasumi.Simplex.det2_expansion
#print axioms Kasumi.Simplex.mixed3_product
#print axioms Kasumi.Simplex.det3_expansion
#print axioms Kasumi.Simplex.grouped_real
#print axioms Kasumi.Simplex.coefficient_eq
#print axioms Kasumi.Simplex.det2_integer
#print axioms Kasumi.Simplex.det3_integer
#print axioms Kasumi.Simplex.grouped_invariant
#print axioms Kasumi.Simplex.enclose
