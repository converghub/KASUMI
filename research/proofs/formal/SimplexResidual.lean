import SimplexNodal
import SimplexUniform

/-! The finite checks involve only volume samples, exact face moments
and a comparison between two tables of Bernstein coefficients. The
conclusion concerns a differentiable physical field on an entire cell. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {F u : Field I} {A : Tensor I} {Z : Scalar I}

def residualTable (R : Faces I) (A : Tensor I) (u : Field I) (target raw : Side I → ℝ)
    (c : Coeff I) (a : Index I (Fintype.card I)) :=
  let e := sampleError (weighted A u) c
  incompatibility R (applyMatrix A u) target raw +
    (e a - ∑ b, e b * avg (lagrange b))

theorem table_criterion [Nonempty I] (g : Geometry F A Z) (hu : ∀ j, Poly 2 (u j))
    (R : Faces I) (target raw : Side I → ℝ) (c : Coeff I) (C : Word I → ℝ) :
    Fits A u (increment target raw) c C ↔
      ∀ a, blend C (node a) = residualTable R A u target raw c a := by
  unfold Fits residualTable
  simp only [balance Fintype.card_ne_zero R (poly_pull g hu),poly_piola g hu,centered_interp,
    avg_interp,interp_node Fintype.card_ne_zero]

theorem table_exists [Nonempty I] (g : Geometry F A Z) (hu : ∀ j, Poly 2 (u j))
    (R : Faces I) (target raw : Side I → ℝ) (c : Coeff I) :
    ∃ C, SymmetricControls C ∧
      ∀ a, blend C (node a) = residualTable R A u target raw c a := by
  obtain ⟨C,hc,h⟩ := fits_exists g hu (increment target raw) c
  exact ⟨C,hc,(table_criterion g hu R target raw c C).mp h⟩

variable {d : ℕ} {F u : Field (Fin d)} {A : Tensor (Fin d)} {Z : Scalar (Fin d)}

theorem whole_cell_bound [Nonempty (Fin d)] (g : Geometry F A Z) (hz : ∀ x, Inside x → 0 < Z x)
    (hu : ∀ j, Poly 2 (u j)) (R : Faces (Fin d)) (target raw : Side (Fin d) → ℝ)
    (c : Coeff (Fin d)) {C : Word (Fin d) → ℝ} (hc : SymmetricControls C)
    (ht : ∀ a, blend C (node a) = residualTable R A u target raw c a)
    {h : Word (Fin d) → ℤ} {s : ℝ} {σ : ℤ}
    (hd : ∀ y, Z y = blend (signedControls h s σ) y)
    {T : ℝ} (hr : ∀ w, Ordered w → |C w| ≤ T * signedControls h s σ w) :
    ∃ U, ∀ x, Inside x → Represents F (transport F Z u (increment target raw) c) U x ∧
      |divergence U (point F x)| ≤ T := by
  obtain ⟨U,hU⟩ := physical_field g hz hu (increment target raw) c
  refine ⟨U,fun x hx => ⟨hU x hx,?_⟩⟩
  rw [← physical_div g (hz x hx).ne' (hU x hx)]
  exact uniform_divergence g hu ((table_criterion g hu R target raw c C).mpr ht)
    hd (ordered_test hc hr) hx (hz x hx)

variable {K : Type}

theorem finite_triangle {Q : Samples K 2} (hq : Checked Q mixed2) (i : K)
    (R : Faces Plane) (target raw : Side Plane → ℝ) (c : Coeff Plane)
    {C : Word Plane → ℝ} (hc : SymmetricControls C)
    (ht : ∀ a, blend C (node a) = residualTable R ((makeGrid Q adj2 det2).metric i)
      (predictor Q i) target raw c a)
    {T : ℝ} (hr : ∀ w, Ordered w → |C w| ≤ T *
      signedControls (mixed2 (cornerData Q i)) (2^Q.exponent i) (Q.sign i) w) :
    ∃ U, ∀ x, Inside x → Represents (domainMap Q i)
      (transport (domainMap Q i) (fun y => Q.sign i * det2 (domainMap Q i) y)
        (predictor Q i) (increment target raw) c) U x ∧
      |divergence U (point (domainMap Q i) x)| ≤ T :=
  whole_cell_bound ((valid_triangle hq).geometry i) ((valid_triangle hq).determinant i)
    ((valid_triangle hq).predictor i) R target raw c hc ht
    (fun y => signed_blend _ y (det2_integer (domain_quadratic Q i) (by positivity)
      (exact_corners hq i) y)) hr

theorem finite_tetrahedron {Q : Samples K 3} (hq : Checked Q mixed3) (i : K)
    (R : Faces Space) (target raw : Side Space → ℝ) (c : Coeff Space)
    {C : Word Space → ℝ} (hc : SymmetricControls C)
    (ht : ∀ a, blend C (node a) = residualTable R ((makeGrid Q adj3 det3).metric i)
      (predictor Q i) target raw c a)
    {T : ℝ} (hr : ∀ w, Ordered w → |C w| ≤ T *
      signedControls (mixed3 (cornerData Q i)) (2^Q.exponent i) (Q.sign i) w) :
    ∃ U, ∀ x, Inside x → Represents (domainMap Q i)
      (transport (domainMap Q i) (fun y => Q.sign i * det3 (domainMap Q i) y)
        (predictor Q i) (increment target raw) c) U x ∧
      |divergence U (point (domainMap Q i) x)| ≤ T :=
  whole_cell_bound ((valid_tetrahedron hq).geometry i) ((valid_tetrahedron hq).determinant i)
    ((valid_tetrahedron hq).predictor i) R target raw c hc ht
    (fun y => signed_blend _ y (det3_integer (domain_quadratic Q i) (by positivity)
      (exact_corners hq i) y)) hr

end Kasumi.Simplex

#print axioms Kasumi.Simplex.table_criterion
#print axioms Kasumi.Simplex.table_exists
#print axioms Kasumi.Simplex.whole_cell_bound
#print axioms Kasumi.Simplex.finite_triangle
#print axioms Kasumi.Simplex.finite_tetrahedron
