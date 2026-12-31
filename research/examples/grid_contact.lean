import grid_interpolation

/-! Check the Cartesian neighbourhood, the unique pressure incidence and the transverse trace of the same initial field on the incident ray. -/
noncomputable section

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}

/-- Zero-based cell address. x is the fast coordinate, y points up.
The trial uses interior cells so every displayed face is a free unknown. -/
structure Cell where
  x : ℕ
  y : ℕ
  z : ℕ

namespace Cell
variable (c : Cell) (d : ℕ)

def right := { c with x := c.x+1 }
def left := { c with x := c.x-1 }
def above := { c with y := c.y+1 }
def below := { c with y := c.y-1 }
def previous := { c with z := c.z-1 }
def ix := c.x + 2*d*(c.y+d*c.z)
def east := c.x + (2*d-1)*(c.y+d*c.z)
def up := (2*d-1)*d*d + c.x + 2*d*(c.y+(d-1)*c.z)
def north := (2*d-1)*d*d + 2*d*(d-1)*d + c.ix d

def interior : Bool := decide (0 < c.x ∧ c.x+1 < 2*d ∧ 0 < c.y ∧
    c.y+1 < d ∧ 0 < c.z ∧ c.z+1 < d)

def incidence : List (ℕ × ℤ) :=
  [(c.left.east d,-1),(c.east d,1),(c.below.up d,-1),(c.up d,1),
    (c.previous.north d,-1),(c.north d,1)]

end Cell

/-- The gas cell is immediately to the right of a solid. The gas curl
uses four neighbouring gas cells. The wet cell lies below gas. -/
structure Address where
  gas : Cell
  water : Cell
  gravity : ℕ
  beam : ℕ
  ray : ℕ

namespace Address
variable (p : Address)

def faces (d : ℕ) : Fin 7 → ℕ :=
  ![p.water.up d,p.gas.left.east d,p.gas.left.left.east d,
    p.gas.east d,p.gas.above.east d,p.gas.up d,p.gas.right.up d]

def InRange (m : Model) (u : Units) (K : ℕ) : Prop :=
  p.beam < K ∧ p.ray < 4 ∧ ∀ i, p.faces u.n.toNat i < m.m2.size

def rangeDecision (m : Model) (u : Units) (K : ℕ) : Decidable (p.InRange m u K) := by
  unfold InRange
  infer_instance

/-- Compare coefficients and ordered sparse entries, not just a phase tag. -/
def matchesRow (m : Model) (j : ℕ) (es : List (ℕ × ℤ))
    (k r : ℤ) (kind : Fin 4) : Bool :=
  match m.rows[j]? with
  | none => false
  | some row => row.entries == es && row.k == k && row.r == r && row.channel == kind

def phase (m : Model) (d : ℕ) (c : Cell) (stiffness : ℤ) (kind : Fin 4) : Bool :=
  c.interior d && matchesRow m (c.ix d) (c.incidence d) (m.C*stiffness*d^2) 0 kind

def tagged (m : Model) (u : Units) : Bool :=
  let d := u.n.toNat
  let gas := fun c => phase m d c 1 1
  let j := 2*d^3+p.gas.left.ix d
  let normal := [(p.gas.left.left.east d,(-1:ℤ)),(p.gas.left.east d,1)]
  gas p.gas && gas p.gas.right && gas p.gas.above && gas p.gas.right.above &&
    gas p.water.above && phase m d p.water 36 1 && phase m d p.gas.left 48 2 &&
    matchesRow m p.gravity [(p.water.up d,1)] (3*m.C*u.n/2) 0 0 &&
    (match m.rows[j]? with
    | none => false
    | some row => row.entries == normal && row.channel == 2 && row.k > 0 && row.r > 0)

end Address

structure Site (m : Model) (u : Units) (K : ℕ) where
  atCell : Address
  allowed : atCell.InRange m u K

namespace Site
variable (s : Site m u K)

def face (i : Fin 7) : m.Col :=
  ⟨s.atCell.faces u.n.toNat i,s.allowed.2.2 i⟩

def axis : Fin K := ⟨s.atCell.beam,s.allowed.1⟩

def incident (a : Archive m u K) :=
  a.target.beam.ray s.axis ⟨s.atCell.ray,s.allowed.2.1⟩

def receives (a : Archive m u K) (j : Fin K) :=
  coefficient (s.face 1).val m.rows[a.target.beam.row j].entries

/-- No other pressure projection is allowed on this face. -/
def isolated (a : Archive m u K) : Bool :=
  (Array.ofFn fun j : Fin K => decide
    (s.receives a j = if j = s.axis then -1 else 0)).all id

def near : Bool :=
  let w := s.atCell.water
  let c := s.atCell.gas
  decide (w.z = c.z ∧ w.y+1 = c.y ∧ (w.x = c.x ∨ w.x = c.x+1))

def OnMesh (a : Archive m u K) : Prop :=
  s.near = true ∧ s.isolated a = true ∧ s.atCell.tagged m u = true ∧
    (a.target.beam.row s.axis).val = s.atCell.gas.ix u.n.toNat ∧
    (s.incident a).i = s.atCell.gas.x

def onMeshDecision (a : Archive m u K) : Decidable (s.OnMesh a) := by
  unfold OnMesh
  infer_instance

theorem face_at (i : Fin 7) : (s.face i).val = s.atCell.faces u.n.toNat i :=
  rfl

end Site

end Kasumi.Grid.Integer.Sparse

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}

namespace Site
variable (s : Site m u K) (a : Archive m u K) (p : Slice)

/-- Arrival in the undeformed material coordinate. The gas cell is on
the right of the face, so its left edge is the address of the contact. -/
def front (c : Column u) (p : Slice) : ℚ :=
  c.x0 / (u.R:ℚ) - c.s / (u.R:ℚ) * p.clock u

def arrives : Prop :=
  front (s.incident a) p = (s.atCell.gas.x:ℚ) / u.n

theorem at_face (hm : s.OnMesh a) (h : s.arrives a p) :
    (s.incident a).ray.front (p.clock u) = (s.incident a).ray.a ∧
    (s.incident a).ray.a = (s.atCell.gas.x:ℝ) / u.n := by
  have he : (s.incident a).i = s.atCell.gas.x := hm.2.2.2.2
  have hq := congrArg (fun q : ℚ => (q:ℝ)) h
  simp only [front,Rat.cast_sub,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast] at hq
  simp only [Ray.front,Column.ray,he,Int.cast_natCast,hq,and_self]

theorem alone (h : s.OnMesh a) (j : Fin K) :
    s.receives a j = if j = s.axis then -1 else 0 := by
  have hi := h.2.1
  simp only [isolated,Array.all_eq_true,id_eq,Array.getElem_ofFn,decide_eq_true_eq] at hi
  simp only [Array.size_ofFn] at hi
  exact hi j j.isLt

def cellForce (n : ℕ) : ℚ :=
  ((u.n * -Quadrature.pressure (a.target.beam.ray s.axis) n:ℤ):ℚ) / ((m.S*m.L:ℤ):ℚ)

theorem force_cell (h : s.OnMesh a) (n : ℕ) :
    a.forceAt n (s.face 1) = s.cellForce a n := by
  rw [Archive.forceAt,m.beamForce_entry]
  have he := s.alone a h
  unfold receives at he
  simp only [cellForce,he,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,
    if_true,neg_one_mul]

theorem applied_cell (h : s.OnMesh a) :
    a.appliedAt p (s.face 1) = s.cellForce a p.n +
      p.w * (s.cellForce a (p.n+1) - s.cellForce a p.n) := by
  simp only [Archive.appliedAt,s.force_cell a h]

end Site

end Kasumi.Grid.Integer.Sparse

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}

namespace Archive
variable (a : Archive m u K)

/-- The volumetric block is the first 2 n³ rows in the CAE mesh. The
initial velocity has zero weighted divergence in every one of them. -/
def closed : Bool :=
  let n := 2*u.n.toNat^3
  let r := m.applyB (a.motion 0).V
  decide (n ≤ m.rows.size) && (Array.range n).all (fun i => get r i == 0)

theorem divergence (hc : m.check = true) (h : a.closed = true) {X : Path m.Col}
    (h₀ : X 0 0 = (a.run hc).states 0) (j : m.Line) (hj : j.val < 2*u.n.toNat^3) :
    (m.dense hc).mesh.row (X 0 0).2 j = 0 := by
  simp only [closed,Bool.and_eq_true,Array.all_eq_true,Array.getElem_range,beq_iff_eq] at h
  simp only [Array.size_range] at h
  rw [h₀]
  change (m.dense hc).mesh.row (scaled m.S (vector m.m2.size (a.motion 0).V)) j = 0
  rw [Integer.Model.row_scaled,← m.applyB_eq hc]
  simp only [vector,h.2 _ hj,Int.cast_zero,zero_div]

end Archive

namespace Site
variable (s : Site m u K)

/-- Staggered x-velocity around the upstream sampling station.
The last ray index bit chooses y and the high bit chooses z. -/
def stencil : Fin 4 → ℕ :=
  let c := s.atCell.gas
  let d := u.n.toNat
  let x := (31*d+10)/20-1
  let y := if s.atCell.ray % 2 = 0 then c.y-1 else c.y+1
  let z := if s.atCell.ray < 2 then c.z-1 else c.z+1
  ![(Cell.mk x c.y c.z).east d,(Cell.mk x c.y z).east d,
    (Cell.mk x y c.z).east d,(Cell.mk x y z).east d]

def sample (k : Fin 4) : m.Col :=
  if h : s.stencil k < m.m2.size then ⟨_,h⟩ else s.face 1

def trace {α : Type} [_root_.Field α] (v : m.Col → α) :=
  (9*v (s.sample 0)+3*v (s.sample 1)+3*v (s.sample 2)+v (s.sample 3))/16

variable (a : Archive m u K) (b : ℤ)

def normal : ℚ :=
  ((s.incident a).q:ℚ)/u.R - ((s.incident a).s:ℚ)/u.R

def upstream : ℚ := s.trace fun i => (get (a.motion 0).V i.val:ℚ)/m.S

def Linked : Prop :=
  (∀ k, s.stencil k < m.m2.size) ∧ a.closed = true ∧ u.R < b ∧
  (s.incident a).s ≠ b ∧ s.upstream a ≠ 0 ∧
  |s.normal a - s.upstream a| ≤ 1/(2*(u.R:ℚ)) ∧
  |((s.incident a).q:ℚ) - (b+((b:ℚ)-u.R)*s.normal a)| ≤ 1/2

def linkDecision : Decidable (s.Linked a b) := by
  unfold Linked
  infer_instance

end Site

end Kasumi.Grid.Integer.Sparse

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}

namespace Site
variable (s : Site m u K) (a : Archive m u K) (b : ℤ) (hc : m.check = true)

structure Coupling (X : Path m.Col) : Prop where
  valid : ∀ k, (s.sample k).val = s.stencil k
  incompressible_start : ∀ j : m.Line, j.val < 2*u.n.toNat^3 →
    (m.dense hc).mesh.row (X 0 0).2 j = 0
  nominal : u.R < b
  modulation : (s.incident a).ray.s ≠ (b:ℝ)/u.R
  present : s.trace (X 0 0).2 ≠ 0
  match_normal :
    |(s.incident a).ray.normal - s.trace (X 0 0).2| ≤ 1/(2*(u.R:ℝ))
  match_strength :
    |((s.incident a).q:ℝ) - (b+((b:ℝ)-u.R)*(s.incident a).ray.normal)| ≤ 1/2

theorem matched {X : Path m.Col} (hi : X 0 0 = (a.run hc).states 0)
    (h : s.Linked a b) : s.Coupling a b hc X := by
  have v : (s.upstream a:ℝ) = s.trace (X 0 0).2 := by
    rw [hi]
    simp only [upstream,trace,Rat.cast_div,Rat.cast_ofNat,Rat.cast_add,
      Rat.cast_mul,Rat.cast_intCast]
    rfl
  have hn : (s.normal a:ℝ) = (s.incident a).ray.normal := by
    simp only [normal,Rat.cast_sub,Rat.cast_div,Rat.cast_intCast]
    rfl
  obtain ⟨hs,hc₀,hb,hu,hv,h₁,h₂⟩ := h
  refine ⟨?_,a.divergence hc hc₀ hi,hb,?_,?_,?_,?_⟩
  · intro k
    simp only [sample,dif_pos (hs k)]
  · change ((s.incident a).s:ℝ)/u.R ≠ _
    exact fun eq => hu (Int.cast_injective ((div_left_inj' u.rpos.ne').mp eq))
  · rw [← v]
    exact Rat.cast_ne_zero.mpr hv
  · rw [← v,← hn]
    exact_mod_cast h₁
  rw [← hn]
  simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_add,Rat.cast_intCast,Rat.cast_mul,
    Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr h₂

end Site

end Kasumi.Grid.Integer.Sparse

end

#print axioms Kasumi.Grid.Integer.Sparse.Site.face_at
#print axioms Kasumi.Grid.Integer.Sparse.Site.at_face
#print axioms Kasumi.Grid.Integer.Sparse.Site.alone
#print axioms Kasumi.Grid.Integer.Sparse.Site.force_cell
#print axioms Kasumi.Grid.Integer.Sparse.Site.applied_cell
#print axioms Kasumi.Grid.Integer.Sparse.Archive.divergence
#print axioms Kasumi.Grid.Integer.Sparse.Site.matched
