import CaseForceEval

/-! A triangular P2 cell. Traces are in dyadic position and velocity
units. Local faces are opposite vertices 0, 1, 2 respectively. -/
namespace Kasumi.CaseForce.Patch

structure Node where
  x : ℤ
  y : ℤ
  u : ℤ
  v : ℤ
  body : ℤ
  deriving Inhabited

structure Tri where
  a : Node
  b : Node
  c : Node
  ab : Node
  ac : Node
  bc : Node
  deriving Inhabited

/-- Six times the signed flux integral on an edge, clockwise normal. -/
def edge (a m b : Node) : ℤ :=
  a.u * (4*m.y-3*a.y-b.y) - a.v * (4*m.x-3*a.x-b.x) +
  4 * (m.u*(b.y-a.y)-m.v*(b.x-a.x)) +
  b.u * (a.y+3*b.y-4*m.y) - b.v * (a.x+3*b.x-4*m.x)

/-- Nodal P2 interpolation on the reference triangle. -/
def node (t : Tri) (i j : Fin 3) : Node :=
  if i = 0 then (if j = 0 then t.a else if j = 1 then t.ab else t.ac)
  else if i = 1 then (if j = 0 then t.ab else if j = 1 then t.b else t.bc)
  else (if j = 0 then t.ac else if j = 1 then t.bc else t.c)

/-- Twice the quadratic Bernstein control on a vertex or edge. -/
def net (f : Node → ℤ) (t : Tri) (i j : Fin 3) : ℤ :=
  if i = j then 2*f (node t i i)
  else 4*f (node t i j)-f (node t i i)-f (node t j j)

def jac (t : Tri) (i j : Fin 3) : ℤ :=
  let dx := net Node.x t
  let dy := net Node.y t
  (dx i 1 - dx i 0) * (dy j 2 - dy j 0) - (dy i 1 - dy i 0) * (dx j 2 - dx j 0)

def orient (t : Tri) : ℤ := if 0 < jac t 0 0 then 1 else -1

def checked (t : Tri) : Bool :=
  every fun i : Fin 3 => every fun j : Fin 3 =>
    decide (0 < orient t * (jac t i j + jac t j i))

def netFlux (t : Tri) : ℤ :=
  orient t * (edge t.a t.ab t.b + edge t.b t.bc t.c + edge t.c t.ac t.a)

/-- Integer moment of a homogeneous cubic on the reference triangle.
The scale is 120. Each repeated barycentric index contributes a factorial. -/
def multiplicity (i j k : Fin 3) : ℤ :=
  if i=j then (if i=k then 6 else 2) else if i=k ∨ j=k then 2 else 1

def coeff (t : Tri) (r i j k : Fin 3) : ℤ :=
  net Node.body t i j * net Node.u t r k - net Node.u t i j * net Node.body t r k

/-- 480 times the skew RT reaction coefficient, in velocity units. -/
def load (t : Tri) (r : Fin 3) : ℤ :=
  total fun i : Fin 3 => total fun j : Fin 3 => total fun k : Fin 3 =>
    multiplicity i j k * coeff t r i j k

theorem cubic_expansion (t : Tri) (r : Fin 3) :
    load t r = ∑ i, ∑ j, ∑ k, multiplicity i j k * coeff t r i j k := by
  simp only [load,total_eq]

end Kasumi.CaseForce.Patch
#print axioms Kasumi.CaseForce.Patch.cubic_expansion
