import SimplexDyadicFlux

/-! Twice the quadratic Bernstein controls. The midpoint formula is
affine in either argument separately. This permits the same integer
data to serve both the tangent and the velocity reconstruction. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]


def polarized (p : Scalar I) (x y : Pt I) :=
  4*p (midpoint ℝ x y) - p x - p y

omit [Fintype I] [DecidableEq I] in
theorem polarized_symm (p : Scalar I) (x y : Pt I) : polarized p x y = polarized p y x := by
  unfold polarized
  rw [midpoint_comm]
  ring

theorem polarized_affine {p : Scalar I} (hp : Poly 2 p) (x : Pt I) :
    Poly 1 (polarized p x) := by
  have he : polarized p x = fun y => 2*p x + ∑ i, D i p x * (y i-x i) := by
    funext y
    rw [polarized,edge_derivative hp]
    ring
  rw [he]
  exact (poly_const _ _).add (poly_sum _ (p := fun i y => D i p x * (y i-x i))
    (fun i _ => (poly_sub (poly_coord i) (poly_const _ _)).scale _))

theorem twice_quadratic {u : Field I} (hu : ∀ i, Poly 2 (u i)) (x : Pt I) (i : I) :
    2 * u i x =
      ∑ f, bary f x * ∑ g, bary g x * edgeControl u f g i := by
  have h : 2 * u i x = polarized (u i) x x := by rw [polarized,midpoint_self]; ring
  rw [h,affine_corner (polarized_affine (hu i) x) x]
  refine sum_congr rfl fun f _ => congrArg (bary f x * ·) ?_
  rw [polarized_symm,affine_corner (polarized_affine (hu i) (knot f)) x]
  exact sum_congr rfl fun g _ => by
    rw [polarized,edgeControl,show midpoint ℝ (knot f) (knot g) = middle f g from
      funext fun j => midpoint_value _ _ j]

theorem twice_local {u : Field I} (hu : ∀ i, Poly 2 (u i)) (e : Labels I) (x : Pt I) (i : I) :
    2 * u i (remap e x) =
      ∑ f, bary f x * ∑ g, bary g x * edgeControl u (e f) (e g) i := by
  rw [twice_quadratic hu,← Equiv.sum_comp e]
  refine sum_congr rfl fun f _ => ?_
  rw [mapped_bary,← Equiv.sum_comp e]
  simp only [mapped_bary]

def integerControl (V : Vertices I ℤ) (E : Edges I ℤ) (f g : Side I) (i : I) :=
  if f = g then 2*V i f else 4*(E i f g + E i g f)-V i f-V i g

theorem control_scale {v : Vertices I ℝ} {e : Edges I ℝ}
    {V : Vertices I ℤ} {E : Edges I ℤ} {t : ℝ}
    (hv : ∀ i f, (V i f : ℝ) = t*v i f) (he : ∀ i f g, (E i f g : ℝ) = t*e i f g)
    (hz : ∀ i f, e i f f = 0) (f g : Side I) (i : I) :
    (integerControl V E f g i : ℝ) = t * edgeControl (nodalField v e) f g i := by
  rw [integerControl,edgeControl,nodalField,nodal_at_knot _ _ (hz i),nodal_at_knot _ _ (hz i)]
  by_cases h : f = g
  · subst g
    rw [if_pos rfl,show middle f f = knot f from by funext a; rw [middle]; ring,
      nodal_at_knot _ _ (hz i)]
    push_cast
    rw [hv]
    ring
  · rw [if_neg h,nodal_at_middle _ _ (hz i) _ _ h]
    push_cast
    rw [hv,hv,he,he]
    ring

theorem tangent_controls {v : Vertices I ℝ} {z : Edges I ℝ}
    {V : Vertices I ℤ} {E : Edges I ℤ} {s : ℝ}
    (hv : ∀ i f, (V i f : ℝ) = s*v i f) (he : ∀ i f g, (E i f g : ℝ) = s*z i f g)
    (hz : ∀ i f, z i f f = 0) (e : Labels I) (r : Side I) (i j : I) :
    localInt (intJac V E) e r i j =
      integerControl V E (e r) (e (some j)) i - integerControl V E (e r) (e none) i := by
  apply (show Function.Injective (fun z : ℤ => (z : ℝ)) from Int.cast_injective)
  dsimp only
  rw [Int.cast_sub,local_int (scaled_jac hv he),local_column (nodal_shape _ _),
    control_scale hv he hz,control_scale hv he hz,mul_sub]

end Kasumi.Simplex

#print axioms Kasumi.Simplex.polarized_symm
#print axioms Kasumi.Simplex.polarized_affine
#print axioms Kasumi.Simplex.twice_quadratic
#print axioms Kasumi.Simplex.twice_local
#print axioms Kasumi.Simplex.control_scale
#print axioms Kasumi.Simplex.tangent_controls
