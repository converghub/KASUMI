import SimplexDyadic

/-! Mesh hypotheses in terms of the stored nodes and integer controls.
Edge data are stored once per unordered pair, zero in the reverse slot
and on the diagonal. The matching predicate uses their symmetric sum. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {C : Type} [Fintype C] [DecidableEq C] {d : ℕ}

structure Samples (C : Type) (d : ℕ) where
  mate : Pairs C (Fin d)
  mobility : Occurrence C (Fin d) → ℝ
  link : Occurrence C (Fin d) → Labels (Fin d)
  corner : C → Vertices (Fin d) DyadicCoord
  edge : C → Edges (Fin d) DyadicCoord
  speed : C → Vertices (Fin d) ℝ
  midSpeed : C → Edges (Fin d) ℝ
  exponent : C → ℕ
  sign : C → ℤ
  lowerBound : C → ℤ
  upperBound : C → ℤ

def domainMap (Q : Samples C d) (i : C) := element (Q.corner i) (Q.edge i)
def cornerData (Q : Samples C d) (i : C) := jacInt (Q.corner i) (Q.edge i) (Q.exponent i)
def predictor (Q : Samples C d) (i : C) := nodalField (Q.speed i) (Q.midSpeed i)

def makeGrid (Q : Samples C d) (adj : Field (Fin d) → Tensor (Fin d))
    (det : Field (Fin d) → Scalar (Fin d)) : Grid C (Fin d) :=
  ⟨Q.mate,Q.mobility,Q.link,domainMap Q,fun i a b x => Q.sign i * adj (domainMap Q i) a b x,
    fun i x => Q.sign i * det (domainMap Q i) x,fun i => Q.sign i,predictor Q⟩

structure Checked (Q : Samples C d) (mixed : Corners (Fin d) ℤ → Word (Fin d) → ℤ) : Prop where
  graph : Grounded Q.mate Q.mobility
  vertices : ∀ i a f, (Q.corner i a f).shift ≤ Q.exponent i
  edges : ∀ i a f g, (Q.edge i a f g).shift ≤ Q.exponent i
  orientation : ∀ i, Oriented (mixed (cornerData Q i)) (Q.sign i) (Q.lowerBound i) (Q.upperBound i)
  links : ∀ z, Q.mate z ≠ z → Q.link z z.2 = (Q.mate z).2
  outward : ∀ z, Q.mate z ≠ z → Opposed (Q.link z) (Q.sign z.1) (Q.sign (Q.mate z).1)
  locations : ∀ z, Q.mate z ≠ z → ∀ a, SharedData (Q.link z) z.2
    (readV (Q.corner z.1) a) (readV (Q.corner (Q.mate z).1) a)
    (readE (Q.edge z.1) a) (readE (Q.edge (Q.mate z).1) a)
  traces : ∀ z, Q.mate z ≠ z → ∀ a, SharedData (Q.link z) z.2
    (Q.speed z.1 a) (Q.speed (Q.mate z).1 a)
    (Q.midSpeed z.1 a) (Q.midSpeed (Q.mate z).1 a)

omit [Fintype C] [DecidableEq C] in
theorem domain_quadratic (Q : Samples C d) (i : C) (a : Fin d) :
    Poly 2 (domainMap Q i a) := element_shape _ _ a

omit [Fintype C] [DecidableEq C] in
theorem exact_corners {Q : Samples C d} {M} (hq : Checked Q M) (i : C) :
    Scaled (domainMap Q i) (cornerData Q i) ((2:ℝ)^Q.exponent i) :=
  dyadic_jac (hq.vertices i) (hq.edges i)

omit [Fintype C] [DecidableEq C] in
theorem valid_grid {Q : Samples C d} {M} (hq : Checked Q M)
    {adj : Field (Fin d) → Tensor (Fin d)} {det : Field (Fin d) → Scalar (Fin d)}
    (hg : ∀ i, Geometry (domainMap Q i) (adj (domainMap Q i)) (det (domainMap Q i)))
    (hd : ∀ i x, Inside x → 0 < (Q.sign i : ℝ)*det (domainMap Q i) x)
    (ha : ∀ i, Density (domainMap Q i)
      (fun a b x => Q.sign i * adj (domainMap Q i) a b x) (Q.sign i)) :
    Valid (makeGrid Q adj det) :=
  ⟨hq.graph,fun i => orient (hg i) _,hd,ha,fun i => nodal_shape (Q.speed i) (Q.midSpeed i),
    hq.links,hq.outward,fun z h => contact_nodes (hq.locations z h),
    fun z h => contact_nodes (hq.traces z h)⟩

omit [Fintype C] [DecidableEq C] in
theorem valid_triangle {Q : Samples C 2} (hq : Checked Q mixed2) : Valid (makeGrid Q adj2 det2) :=
  valid_grid hq (fun i => geometry2 (domain_quadratic Q i))
    (fun i _ hx => (orientation2 (domain_quadratic Q i) (by positivity) (exact_corners hq i)
      (hq.orientation i) hx).1)
    (fun i => density2 (domainMap Q i) _)

omit [Fintype C] [DecidableEq C] in
theorem valid_tetrahedron {Q : Samples C 3} (hq : Checked Q mixed3) : Valid (makeGrid Q adj3 det3) :=
  valid_grid hq (fun i => geometry3 (domain_quadratic Q i))
    (fun i _ hx => (orientation3 (domain_quadratic Q i) (by positivity) (exact_corners hq i)
      (hq.orientation i) hx).1)
    (fun i => density3 (domainMap Q i) _)

end Kasumi.Simplex

#print axioms Kasumi.Simplex.domain_quadratic
#print axioms Kasumi.Simplex.exact_corners
#print axioms Kasumi.Simplex.valid_grid
#print axioms Kasumi.Simplex.valid_triangle
#print axioms Kasumi.Simplex.valid_tetrahedron
