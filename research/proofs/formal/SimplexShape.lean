import SimplexTetra

/-! P2 interpolation in barycentric coordinates. The slot 'none' is the
origin, and edge slots may be stored in either orientation. Put a midpoint
value in exactly one orientation, and zero in the other and on the diagonal. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

def bary (f : Side I) : Scalar I :=
  match f with
  | none => slack
  | some i => coord i

def baryGrad (f : Side I) (i : I) :=
  match f with
  | none => (-1 : ℝ)
  | some j => if j = i then (1 : ℝ) else 0

def vertexShape (f : Side I) (x : Pt I) := bary f x * (2 * bary f x - 1)
def edgeShape (f g : Side I) (x : Pt I) := 4 * (bary f x * bary g x)

def nodal (v : Side I → ℝ) (e : Side I → Side I → ℝ) (x : Pt I) :=
  (∑ f, v f * vertexShape f x) + ∑ f, ∑ g, e f g * edgeShape f g x

def nodalField (v : I → Side I → ℝ) (e : I → Side I → Side I → ℝ) (a : I) :=
  nodal (v a) (e a)

theorem poly_bary (f : Side I) : Poly 1 (bary f) := by
  cases f with
  | none => exact poly_slack
  | some i => exact poly_coord i

theorem poly_vertex (f : Side I) : Poly 2 (vertexShape f) :=
  poly_mul (poly_bary f) (poly_sub ((poly_bary f).scale _) (poly_const _ _))

theorem poly_edge (f g : Side I) : Poly 2 (edgeShape f g) :=
  (poly_mul (poly_bary f) (poly_bary g)).scale _

theorem poly_nodal (v : Side I → ℝ) (e : Side I → Side I → ℝ) : Poly 2 (nodal v e) :=
  (poly_sum _ (p := fun f x => v f * vertexShape f x)
    (fun f _ => (poly_vertex f).scale _)).add
    (poly_sum _ (p := fun f x => ∑ g, e f g * edgeShape f g x)
      (fun f _ => poly_sum _ (p := fun g x => e f g * edgeShape f g x)
        (fun g _ => (poly_edge f g).scale _)))

theorem nodal_shape (v : I → Side I → ℝ) (e : I → Side I → Side I → ℝ) (a : I) :
    Poly 2 (nodalField v e a) := poly_nodal _ _

theorem bary_der (f : Side I) (i : I) (x : Pt I) : HasD i (bary f) (baryGrad f i) x := by
  cases f with
  | some j => exact hasD_coord i j x
  | none =>
    have h := hasD_sum univ (p := coord) (b := fun j => if j = i then 1 else 0)
      (fun j _ => hasD_coord i j x)
    simpa [baryGrad,bary,slack,coord] using (hasD_const i 1 x).minus h

theorem vertex_der (f : Side I) (i : I) (x : Pt I) :
    HasD i (vertexShape f) ((4*bary f x-1)*baryGrad f i) x := by
  have h := bary_der f i x
  have he := h.times ((h.smul 2).minus (hasD_const i 1 x))
  unfold vertexShape
  convert he using 1
  ring

theorem edge_der (f g : Side I) (i : I) (x : Pt I) :
    HasD i (edgeShape f g) (4*(bary f x*baryGrad g i+bary g x*baryGrad f i)) x := by
  have he := ((bary_der f i x).times (bary_der g i x)).smul 4
  unfold edgeShape
  convert he using 1
  ring

theorem nodal_derivative (v : Side I → ℝ) (e : Side I → Side I → ℝ) (i : I) (x : Pt I) :
    D i (nodal v e) x =
      (∑ f, v f * ((4*bary f x-1)*baryGrad f i)) +
      ∑ f, ∑ g, e f g * (4*(bary f x*baryGrad g i+bary g x*baryGrad f i)) := by
  have hv := hasD_sum univ (p := fun f y => v f * vertexShape f y)
    (b := fun f => v f * ((4*bary f x-1)*baryGrad f i))
    (fun f _ => (vertex_der f i x).smul _)
  have he (f : Side I) := hasD_sum univ (p := fun g y => e f g * edgeShape f g y)
    (b := fun g => e f g * (4*(bary f x*baryGrad g i+bary g x*baryGrad f i)))
    (fun g _ => (edge_der f g i x).smul _)
  exact (hv.plus (hasD_sum univ
    (p := fun f y => ∑ g, e f g * edgeShape f g y)
    (b := fun f => ∑ g, e f g * (4*(bary f x*baryGrad g i+bary g x*baryGrad f i)))
    (fun f _ => he f))).der

def knot (f : Side I) : Pt I := fun i => if some i = f then 1 else 0
def middle (f g : Side I) : Pt I := fun i => (knot f i+knot g i)/2

theorem bary_knot (f g : Side I) : bary f (knot g) = if f = g then 1 else 0 := by
  cases f <;> cases g <;> simp [bary,knot,slack,coord]

theorem bary_middle (f g h : Side I) :
    bary f (middle g h) = (bary f (knot g)+bary f (knot h))/2 := by
  cases f with
  | none =>
    simp only [bary,slack,middle,div_eq_mul_inv,← sum_mul,sum_add_distrib]
    ring
  | some i => rfl

theorem vertex_at_knot (f g : Side I) :
    vertexShape f (knot g) = if f = g then 1 else 0 := by
  rw [vertexShape,bary_knot]
  split <;> norm_num

theorem vertex_at_middle (f g h : Side I) (he : g ≠ h) : vertexShape f (middle g h) = 0 := by
  simp only [vertexShape,bary_middle,bary_knot]
  by_cases h₁ : f = g
  · simp [h₁,he]
  by_cases h₂ : f = h
  · norm_num [h₁,h₂,he.symm]
  · simp [h₁,h₂]

theorem nodal_at_knot (v : Side I → ℝ) (e : Side I → Side I → ℝ)
    (he : ∀ f, e f f = 0) (g : Side I) : nodal v e (knot g) = v g := by
  have hz (f h : Side I) : e f h * edgeShape f h (knot g) = 0 := by
    by_cases hf : f = g
    · by_cases hh : h = g
      · simp [hf,hh,he]
      · simp [edgeShape,bary_knot,hh]
    · simp [edgeShape,bary_knot,hf]
  simp [nodal,vertex_at_knot,hz]

theorem nodal_at_middle (v : Side I → ℝ) (e : Side I → Side I → ℝ)
    (he : ∀ f, e f f = 0) (g h : Side I) (hne : g ≠ h) :
    nodal v e (middle g h) = e g h + e h g := by
  have hs (f j : Side I) :
      e f j * edgeShape f j (middle g h) =
        (if f = g then if j = h then e g h else 0 else 0) +
        (if f = h then if j = g then e h g else 0 else 0) := by
    by_cases hfg : f = g <;> by_cases hfh : f = h <;>
      by_cases hjg : j = g <;> by_cases hjh : j = h <;>
      first | exact (hne (hfg.symm.trans hfh)).elim
            | exact (hne (hjg.symm.trans hjh)).elim
            | norm_num [hfg,hfh,hjg,hjh,hne,hne.symm,edgeShape,bary_middle,bary_knot,he]
  simp only [nodal,vertex_at_middle _ g h hne,mul_zero,sum_const_zero,zero_add,hs,
    sum_add_distrib]
  rw [sum_comm (f := fun f j => if f = g then if j = h then e g h else 0 else 0),
      sum_comm (f := fun f j => if f = h then if j = g then e h g else 0 else 0)]
  simp

end Kasumi.Simplex

#print axioms Kasumi.Simplex.poly_bary
#print axioms Kasumi.Simplex.poly_vertex
#print axioms Kasumi.Simplex.poly_edge
#print axioms Kasumi.Simplex.poly_nodal
#print axioms Kasumi.Simplex.nodal_shape
#print axioms Kasumi.Simplex.bary_der
#print axioms Kasumi.Simplex.vertex_der
#print axioms Kasumi.Simplex.edge_der
#print axioms Kasumi.Simplex.nodal_derivative
#print axioms Kasumi.Simplex.bary_knot
#print axioms Kasumi.Simplex.bary_middle
#print axioms Kasumi.Simplex.vertex_at_knot
#print axioms Kasumi.Simplex.vertex_at_middle
#print axioms Kasumi.Simplex.nodal_at_knot
#print axioms Kasumi.Simplex.nodal_at_middle
