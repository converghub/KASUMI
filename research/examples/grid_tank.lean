import grid_contact

/-! Cartesian tank, complete assembly, weak momentum tests and rational initial data of the benchmark. -/
noncomputable section

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}

deriving instance DecidableEq for Row
deriving instance DecidableEq for Model

/-- A Cartesian reference tank. All interface weights are the already
quantized row numerators. The material mask can come from any geometry.
Only internal faces have unknowns. -/
inductive Medium
  | gas | water | solid
  deriving DecidableEq

inductive Axis
  | x | y | z
  deriving DecidableEq

structure Tank where
  d : ℕ
  steps : ℕ
  level : ℕ
  density : ℤ
  shear : ℤ
  slip : ℤ
  drag : ℤ
  material : Array Medium

namespace Tank
open Medium
variable (g : Tank)

def axes := [Axis.x, Axis.y, Axis.z]
def pairs := [(Axis.x, Axis.y),(Axis.x, Axis.z),(Axis.y, Axis.z)]

def coord (a : Axis) (c : Cell) : ℕ :=
  match a with
  | .x => c.x
  | .y => c.y
  | .z => c.z

def dim (a : Axis) := if a = .x then 2*g.d else g.d

def next (a : Axis) (c : Cell) : Cell :=
  match a with
  | .x => c.right
  | .y => c.above
  | .z => { c with z := c.z+1 }

def prev (a : Axis) (c : Cell) : Cell :=
  match a with
  | .x => c.left
  | .y => c.below
  | .z => c.previous

def positive (a : Axis) (c : Cell) : ℕ :=
  match a with
  | .x => c.east g.d
  | .y => c.up g.d
  | .z => c.north g.d

def inside (a : Axis) (c : Cell) := decide (coord a c + 1 < g.dim a)

def east (a : Axis) (c : Cell) :=
  if g.inside a c then some (g.positive a c) else none

def west (a : Axis) (c : Cell) :=
  if coord a c = 0 then none else some (g.positive a (prev a c))

noncomputable def point (w : ℕ → ℝ) (i : Option ℕ) : ℝ :=
  match i with
  | some k => w k
  | none => 0

theorem shared (c : Cell) (a : Axis) (h : g.inside a c = true) :
    g.east a c = g.west a (next a c) := by
  cases a <;> simp [east,west,h,coord,next,prev,Cell.right,Cell.above,Cell.left,
    Cell.below,Cell.previous]

theorem right_wall (c : Cell) (a : Axis) (h : g.inside a c = false) (v : ℕ → ℝ) :
    point v (g.east a c) = 0 := by simp [east,h,point]

theorem left_wall (c : Cell) (a : Axis) (h : coord a c = 0) (v : ℕ → ℝ) :
    point v (g.west a c) = 0 := by simp [west,h,point]

def decode (d j : ℕ) : Cell :=
  ⟨j % (2*d),j / (2*d) % d,j / (2*d) / d⟩

def cells := (List.range (2*g.d^3)).map (decode g.d)

def phase (c : Cell) := g.material.getD (c.ix g.d) gas

def densityAt (c : Cell) : ℤ :=
  match g.phase c with
  | .gas => 1
  | .water => 4
  | .solid => g.density

def admissible (c : Cell) : Prop :=
  (g.phase c = solid ∧ c.interior g.d = true) ∨
  g.phase c = if c.y < g.level then water else gas

def live : Prop :=
  0 < g.d ∧ 0 < g.steps ∧ 0 < g.level ∧ g.level < g.d ∧
  0 < g.density ∧ 0 < g.shear ∧ 0 ≤ g.slip ∧ 0 ≤ g.drag ∧
  g.material.size = 2*g.d^3 ∧ (∀ c ∈ g.cells, g.admissible c) ∧
  (∀ q ∈ [gas, water, solid], ∃ c ∈ g.cells, g.phase c = q)

def liveDecision : Decidable g.live := by
  unfold live admissible
  infer_instance

end Tank

end Kasumi.Grid.Integer.Sparse

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}

namespace Tank
open Medium
variable (g : Tank)

/-- Integer round-to-nearest, with ties going to the even numerator. -/
def nearest (a b : ℤ) :=
  let k := a / b
  if 2*(a % b) < b ∨ (2*(a % b) = b ∧ k % 2 = 0) then k else k+1

def mass := (axes.flatMap fun a => (g.cells.filter (g.inside a)).map
  fun c => g.densityAt c + g.densityAt (next a c)).toArray

def moduli (c : Cell) : ℤ :=
  match g.phase c with
  | gas => 1
  | water => 36
  | solid => 48

def mu (c : Cell) : ℤ := if g.phase c = solid then g.shear else 0

def viscosity (c : Cell) : ℤ :=
  match g.phase c with
  | gas => 512
  | water => 128
  | solid => 32

def label (c : Cell) : Fin 4 := if g.phase c = solid then 2 else 1

def term (j : Option ℕ) (b : ℤ) :=
  match j with
  | none => []
  | some i => [(i,b)]

def normal (a : Axis) (c : Cell) :=
  term (g.west a c) (-1) ++ term (g.east a c) 1

def volumetric (c : Cell) : Row :=
  ⟨axes.flatMap (fun a => g.normal a c),16 * g.moduli c * g.d^2,0,g.label c⟩

def axial (a : Axis) (c : Cell) : Row :=
  ⟨g.normal a c,32 * g.mu c * g.d^2,
    nearest (128 * g.steps * (g.d:ℤ)^2) (g.viscosity c),g.label c⟩

def edgeLive (a b : Axis) (c : Cell) : Bool :=
  g.inside a c && g.inside b c && decide (g.phase (next a c) = g.phase c ∧
    g.phase (next b c) = g.phase c ∧ g.phase (next a (next b c)) = g.phase c)

def cross (a b : Axis) (c : Cell) :=
  term (g.east a c) (-1) ++ term (g.east a (next b c)) 1

def shearRow (a b : Axis) (c : Cell) : Row :=
  ⟨g.cross a b c ++ g.cross b a c,16 * g.mu c * g.d^2,
    nearest (64 * g.steps * (g.d:ℤ)^2) (g.viscosity c),g.label c⟩

def different (a : Axis) (c : Cell) :=
  g.inside a c && decide (g.phase (next a c) ≠ g.phase c)

def contact (a : Axis) (c : Cell) :=
  decide (g.phase c = solid ∨ g.phase (next a c) = solid)

def tangent (a : Axis) (c : Cell) (s : ℤ) :=
  term (g.west a c) s ++ term (g.east a c) s

def ordered (es : List (ℕ × ℤ)) := es.mergeSort (fun x y => x.1 ≤ y.1)

def jump (a b : Axis) (c : Cell) : Row :=
  ⟨ordered (g.tangent b c (-1) ++ g.tangent b (next a c) 1),0,
     if g.contact a c then g.slip else g.drag,
     if g.contact a c then 3 else 0⟩

def dryAbove (c : Cell) :=
  g.inside .y c && decide (g.phase c = water ∧ g.phase c.above = gas)

def gravity (c : Cell) : Row := ⟨term (g.east .y c) 1,24*g.d,0,0⟩

def bulk := g.cells.map g.volumetric
def stretch := axes.flatMap fun a => g.cells.map (g.axial a)
def distortion := pairs.flatMap fun p =>
  (g.cells.filter (g.edgeLive p.1 p.2)).map (g.shearRow p.1 p.2)
def exchange := axes.flatMap fun a => (axes.filter fun b => decide (a ≠ b)).flatMap fun b =>
  (g.cells.filter (g.different a)).map (g.jump a b)
def free := (g.cells.filter g.dryAbove).map g.gravity

def build : Model := ⟨2*g.steps,16,2^32,(g.d:ℤ)^3,g.mass,
  (g.bulk ++ g.stretch ++ g.distortion ++ g.exchange ++ g.free).toArray⟩

theorem visc_labels (a b : Axis) (c : Cell) :
    ((g.axial a c).channel = 2 ↔ g.phase c = solid) ∧
    ((g.shearRow a b c).channel = 1 ↔ g.phase c ≠ solid) := by
  by_cases h : g.phase c = solid <;> simp [axial,shearRow,label,h]

theorem slip_label (a b : Axis) (c : Cell) :
    (g.jump a b c).channel = 3 ↔ g.phase c = solid ∨ g.phase (next a c) = solid := by
  by_cases h : g.phase c = solid ∨ g.phase (next a c) = solid <;> simp [jump,contact,h]

end Tank

end Kasumi.Grid.Integer.Sparse

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}

namespace Tank
variable (g : Tank) (w : ℕ → ℝ)

noncomputable def evaluate (es : List (ℕ × ℤ)) : ℝ :=
  (es.map (fun e => (e.2:ℝ) * w e.1)).sum

theorem concatenate (es fs : List (ℕ × ℤ)) :
    evaluate w (es ++ fs) = evaluate w es + evaluate w fs := by
  simp [evaluate]

theorem single (i : Option ℕ) (v : ℤ) :
    evaluate w (term i v) = v * point w i := by
  cases i <;> simp [evaluate,term,point]

theorem sorted (es : List (ℕ × ℤ)) : evaluate w (ordered es) = evaluate w es := by
  unfold evaluate ordered
  exact ((List.mergeSort_perm _ _).map _).sum_eq

noncomputable def strain (a : Axis) (c : Cell) :=
  point w (g.east a c) - point w (g.west a c)

noncomputable def trace (a : Axis) (c : Cell) :=
  (point w (g.east a c) + point w (g.west a c))/2

theorem axial_strain (a : Axis) (c : Cell) :
    evaluate w (g.axial a c).entries = g.strain w a c := by
  simp [axial,normal,concatenate,single,strain,sub_eq_neg_add]

theorem volume_strain (c : Cell) :
    evaluate w (g.volumetric c).entries =
      g.strain w .x c + g.strain w .y c + g.strain w .z c := by
  simp [volumetric,axes,normal,concatenate,single,strain,sub_eq_neg_add]
  ring

theorem symmetric_strain (a b : Axis) (c : Cell) :
    evaluate w (g.shearRow a b c).entries =
      (point w (g.east a (next b c)) - point w (g.east a c)) +
      (point w (g.east b (next a c)) - point w (g.east b c)) := by
  simp [shearRow,cross,concatenate,single,sub_eq_neg_add,add_assoc]

theorem relative_tangent (a b : Axis) (c : Cell) :
    evaluate w (g.jump a b c).entries =
      2 * (g.trace w b (next a c) - g.trace w b c) := by
  simp [jump,sorted,tangent,concatenate,single,trace]
  ring

theorem gravity_motion (c : Cell) :
    evaluate w (g.gravity c).entries = point w (g.east .y c) := by
  simp [gravity,single]

def extend (v : Fin n → ℝ) (i : ℕ) :=
  if h : i < n then v ⟨i,h⟩ else 0

theorem single_entry (x : Fin n → ℝ) (e : ℕ × ℤ) (h : e.1 < n) :
    (∑ i : Fin n, ((if e.1 = i.val then e.2 else 0 : ℤ):ℝ) * x i) =
      (e.2:ℝ) * extend x e.1 := by
  have he (i : Fin n) : e.1 = i.val ↔ (⟨e.1,h⟩ : Fin n) = i := by rw [Fin.ext_iff]
  simp [extend,h,he,ite_mul]

theorem sum_eq (v : Fin n → ℝ) (es : List (ℕ × ℤ)) (h : ∀ e ∈ es, e.1 < n) :
    (∑ i : Fin n, (coefficient i es:ℝ) * v i) = evaluate (extend v) es := by
  induction es with
  | nil => simp [evaluate,coefficient]
  | cons e es ih =>
    rw [List.forall_mem_cons] at h
    simp only [coefficient,Int.cast_add,add_mul,Finset.sum_add_distrib]
    rw [single_entry _ _ h.1,ih h.2]
    simp [evaluate]

theorem read (hc : m.check = true) (v : Field m.Col) (j : m.Line) :
    (m.dense hc).mesh.row v j = evaluate (extend v) m.rows[j].entries :=
  sum_eq v _ ((m.valid hc).bounded j)

end Tank

end Kasumi.Grid.Integer.Sparse

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}

namespace Tank
open Medium
variable (g : Tank)

/-- The coefficients are proposals extracted from the input. Checking
uses the complete regenerated operator, including every masked stencil. -/
def recover (m : Model) (d N : ℕ) : Tank :=
  let size := 2*d^3
  let row (j : ℕ) := m.rows.getD j ⟨[],0,0,0⟩
  let cells := Array.range size
  let mask := cells.map fun j =>
    if (row j).k = 16*(d:ℤ)^2 then gas else
    if (row j).k = 16*36*(d:ℤ)^2 then water else solid
  let j := (cells.find? fun i => decide (mask.getD i gas = solid)).getD 0
  let left := (decode d j).left
  let rho := get m.m2 (left.east d) - (if mask.getD (left.ix d) gas = gas then 1 else 4)
  let mu := (row (size+j)).k / (32*(d:ℤ)^2)
  let visc (i : Fin 4) :=
    ((m.rows.find? fun r => decide (r.channel = i)).map Row.r).getD 0
  let level := ((Array.range d).filter fun y => decide (mask.getD (2*d*y) gas = water)).size
  ⟨d,N,level,rho,mu,visc 3,visc 0,mask⟩

def gasRows := (g.cells.filter fun c => decide (g.phase c = gas)).map (Cell.ix · g.d)

def address (b : Beam m.Line (Fin K) u) :=
  List.ofFn fun j : Fin K => (b.row j).val

def points (b : Beam m.Line (Fin K) u) :=
  Array.ofFn fun j => Array.ofFn fun k => (b.ray j k).i

def targets (b : Beam m.Line (Fin K) u) :=
  Array.ofFn fun j => Array.replicate 4 (((b.row j).val:ℤ) % (2*u.n))

def aligned (b : Beam m.Line (Fin K) u) : Prop :=
  address b = g.gasRows ∧ points b = targets b

def alignedDecision (b : Beam m.Line (Fin K) u) : Decidable (g.aligned b) := by
  unfold aligned
  infer_instance

theorem illuminated {b : Beam m.Line (Fin K) u} (h : g.aligned b)
    (j : Fin K) (k : Fin 4) : (b.ray j k).i = ((b.row j).val:ℤ) % (2*u.n) := by
  have ht := congrArg (fun xs : Array (Array ℤ) => get (xs.getD j.val #[]) k.val) h.2
  simpa [points,targets,get,Array.getD,j.isLt,k.isLt] using ht

theorem locations {b : Beam m.Line (Fin K) u} (h : g.aligned b) (i : ℕ) :
    (∃ j, (b.row j).val = i) ↔ ∃ c ∈ g.cells, g.phase c = gas ∧ c.ix g.d = i := by
  have hx := congrArg (i ∈ ·) h.1
  simpa [address,gasRows,List.mem_ofFn,List.mem_map,List.mem_filter,and_assoc] using hx.to_iff

end Tank

end Kasumi.Grid.Integer.Sparse

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}

namespace Archive
variable (a : Archive m u K) (g : Tank)

/-- The inferred parameters are checked by regeneration, independently
of the time stepping and positivity tests in Archive.check and Model.check. -/
def Corresponds (N : ℕ) :=
  g.live ∧ g.d = u.n.toNat ∧ g.steps = N ∧ g.build = m ∧
  g.aligned a.target.beam ∧ g.aligned a.selected.beam ∧
  (a.motion 0).D = Array.replicate m.m2.size 0 ∧ a.closed = true

def geometry (N : ℕ) : Bool :=
  letI := g.liveDecision
  letI := g.alignedDecision a.target.beam
  letI := g.alignedDecision a.selected.beam
  decide (g.live ∧ g.d = u.n.toNat ∧ g.steps = N ∧ g.build = m ∧
    g.aligned a.target.beam ∧ g.aligned a.selected.beam ∧
    (a.motion 0).D = Array.replicate m.m2.size 0 ∧ a.closed = true)

theorem geometry_iff : a.geometry g N = true ↔ a.Corresponds g N := by
  simp [geometry,Corresponds]

end Archive

namespace Tank
variable (g : Tank)

theorem at_material (h : g.live) (c : Cell) (hc : c ∈ g.cells) (hn : g.phase c ≠ .solid) :
    g.phase c = if c.y < g.level then .water else .gas := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ok,_⟩ := h
  rcases ok c hc with hs|hf
  · exact (hn hs.1).elim
  exact hf

end Tank

end Kasumi.Grid.Integer.Sparse

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}

namespace Model
variable (m : Model) (hc : m.check = true)

/-- A test displacement measures each restoring stress and each dissipative
stress on precisely the same stencil as the state. -/
noncomputable def stress (x : State m.Col) (j : m.Line) :=
  (m.dense hc).mesh.spring j * Tank.evaluate (Tank.extend x.1) m.rows[j].entries +
  (m.dense hc).mesh.drag j * Tank.evaluate (Tank.extend x.2) m.rows[j].entries

noncomputable def momentum (v w : Field m.Col) :=
  ∑ i, (m.dense hc).mesh.mass i * v i * w i

noncomputable def internal (x : State m.Col) (w : Field m.Col) :=
  ∑ j, m.stress hc x j * Tank.evaluate (Tank.extend w) m.rows[j].entries

theorem virtual_work (x : State m.Col) (w : Field m.Col) :
    pairing ((m.dense hc).mesh.load x.1 x.2) w = m.internal hc x w := by
  simp only [Mesh.load,Mesh.adjoint,internal,stress,Tank.read hc]

theorem momentum_rate (x : State m.Col) (f w : Field m.Col) :
    m.momentum hc ((m.dense hc).mesh.rate f x).2 w =
      pairing f w - m.internal hc x w := by
  rw [← m.virtual_work hc]
  simp only [momentum,rate,pairing,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_div_cancel₀ _ ((m.dense hc).mesh.positive i).ne',sub_mul]

theorem equation (F : ℕ → ℝ → Field m.Col) (h : ℝ) (X : Path m.Col)
    (hx : March (m.dense hc).mesh N h F X)
    (n : ℕ) (hn : n < N) (t : ℝ) (ht : t ∈ Set.Icc 0 h) :
    HasDerivWithinAt (fun s => (X n s).1) (X n t).2 (Set.Icc 0 h) t ∧
    ∀ w, HasDerivWithinAt (fun s => m.momentum hc (X n s).2 w)
      (pairing (F n t) w - m.internal hc (X n t) w) (Set.Icc 0 h) t := by
  have dh := hx.trace n hn t ht
  constructor
  · exact (hasFDerivAt_fst (𝕜 := ℝ) (p := X n t)).comp_hasDerivWithinAt t dh
  intro w
  rw [← m.momentum_rate hc]
  have hv : HasDerivWithinAt (fun s => (X n s).2)
      ((m.dense hc).mesh.rate (F n t) (X n t)).2 (Set.Icc 0 h) t :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := X n t)).comp_hasDerivWithinAt t dh
  exact HasDerivWithinAt.sum (A := fun i s => (m.dense hc).mesh.mass i * (X n s).2 i * w i)
    fun i _ => ((hasDerivWithinAt_pi.mp hv i).const_mul _).mul_const _

end Model

end Kasumi.Grid.Integer.Sparse

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}

namespace Benchmark
open Tank Medium

/-- Dimensionless data of the published case, evaluated with rationals.
The boundary band is the same closed 10^-8 band as for imported bodies. -/
def place (c : Cell) : Medium :=
  let center := fun j : ℕ => (2*(j:ℚ)+1)/24
  let r2 := (center c.x - 129/100)^2 + (center c.y - 11/25)^2 +
    (center c.z - 1/2)^2
  if r2 ≤ (23/100 + 1/100000000 : ℚ)^2 then solid
  else if c.y < 6 then water else gas

def grid : Tank :=
  ⟨12,96,6,2,6,2304,4608,(Array.range (2*12^3)).map (place ∘ decode 12)⟩

def even (v : ℚ) : ℤ := nearest v.num v.den

def potential (c : Cell) : ℤ :=
  let x := (c.x:ℚ)/12
  let y := (c.y:ℚ)/12
  let z := (2*(c.z:ℚ)+1)/24
  let radius : ℚ := 11/50
  let l := 1 - ((x-31/20)^2 + (y-3/4)^2) / radius^2
  if l ≤ 0 then 0 else
  if [c,c.left,c.below,c.left.below].all (fun i => decide (place i = gas))
  then even (2^32 * 12 * (29/50) * (1/50) * radius * l^3 * (4*z*(1-z))^2)
  else 0

def wind (a : Axis) (c : Cell) : ℤ :=
  match a with
  | .x => potential c.right.above - potential c.right
  | .y => potential c.above - potential c.right.above
  | .z => 0

def initial : Array ℤ :=
  (axes.flatMap fun a => (grid.cells.filter (grid.inside a)).map (wind a)).toArray

/-- k = 4 is the centre. The other four indices are quarter-face points. -/
def inset (j : ℕ) (higher : Bool) (k : ℕ) : ℚ :=
  ((j:ℚ)+1/2+(if k = 4 then 0 else if higher then 1/4 else -1/4))/12

def data (v : Array ℤ) (c : Cell) (k : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  let y := decide (k%2 = 1)
  let z := decide (2 ≤ k)
  let cy := inset c.y y k
  let cz := inset c.z z k
  let x0 := even (4096*(15/8-(2*(cz-1/2)^2+(cy-3/4)^2)/16))
  let j := if y then min (c.y+1) 11 else c.y-1
  let l := if z then min (c.z+1) 11 else c.z-1
  let getX := fun j l => get v ((Cell.mk 18 j l).east 12)
  let t := getX c.y c.z
  let sample := if k=4 then 16*t else
    9*t + 3*getX j c.z + 3*getX c.y l + getX j l
  let normal := nearest (4096*sample) (16*2^32)
  let base := even (4096*41/40)
  let q := base + nearest ((base-4096)*normal) 4096
  (c.x,x0,q-normal,q)

def read (b : Beam m.Line (Fin K) u) (j : Fin K) (k : Fin 4) :=
  let r := b.ray j k
  (r.i,r.x0,r.s,r.q)

def expected (b : Beam m.Line (Fin K) u) (v : Array ℤ) (center : Bool)
    (j : Fin K) (k : Fin 4) :=
  data v (decode 12 (b.row j).val) (if center then 4 else k.val)

def packed (f : Fin K → Fin 4 → ℤ × ℤ × ℤ × ℤ) :=
  Array.ofFn fun j => Array.ofFn (f j)

def check (a : Archive m u K) (N : ℕ) : Bool :=
  let v := (a.motion 0).V
  a.geometry grid N && decide (u.R = 4096 ∧ u.B = 256 ∧ u.D = 2^36) &&
    decide (v = initial) && a.alternative.isSome &&
    decide (packed (read a.target.beam) = packed (expected a.target.beam v false)) &&
    decide (packed (read a.selected.beam) = packed (expected a.selected.beam v true))

theorem unpack {f h : Fin K → Fin 4 → ℤ × ℤ × ℤ × ℤ} (p : packed f = packed h) :
    f = h := by
  funext j k
  have he := congrArg (fun xs : Array (Array (ℤ × ℤ × ℤ × ℤ)) =>
    (xs.getD j.val #[]).getD k.val (0,0,0,0)) p
  simpa [packed,Array.getD,j.isLt,k.isLt] using he

structure Reference (a : Archive m u K) (N : ℕ) : Prop where
  mesh : a.Corresponds grid N
  units : u.R = 4096 ∧ u.B = 256 ∧ u.D = 2^36
  vortex : (a.motion 0).V = initial
  alternate : a.alternative.isSome = true
  four : read a.target.beam = expected a.target.beam initial false
  center : read a.selected.beam = expected a.selected.beam initial true

theorem reference (a : Archive m u K) (h : check a N = true) : Reference a N := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,Archive.geometry_iff] at h
  obtain ⟨⟨⟨⟨⟨hm,hu⟩,hv⟩,ha⟩,he⟩,hs⟩ := h
  rw [hv] at he hs
  exact ⟨hm,hu,hv,ha,unpack he,unpack hs⟩

end Benchmark

end Kasumi.Grid.Integer.Sparse

end

#print axioms Kasumi.Grid.Integer.Sparse.Tank.shared
#print axioms Kasumi.Grid.Integer.Sparse.Tank.right_wall
#print axioms Kasumi.Grid.Integer.Sparse.Tank.left_wall
#print axioms Kasumi.Grid.Integer.Sparse.Tank.visc_labels
#print axioms Kasumi.Grid.Integer.Sparse.Tank.slip_label
#print axioms Kasumi.Grid.Integer.Sparse.Tank.concatenate
#print axioms Kasumi.Grid.Integer.Sparse.Tank.single
#print axioms Kasumi.Grid.Integer.Sparse.Tank.sorted
#print axioms Kasumi.Grid.Integer.Sparse.Tank.axial_strain
#print axioms Kasumi.Grid.Integer.Sparse.Tank.volume_strain
#print axioms Kasumi.Grid.Integer.Sparse.Tank.symmetric_strain
#print axioms Kasumi.Grid.Integer.Sparse.Tank.relative_tangent
#print axioms Kasumi.Grid.Integer.Sparse.Tank.gravity_motion
#print axioms Kasumi.Grid.Integer.Sparse.Tank.single_entry
#print axioms Kasumi.Grid.Integer.Sparse.Tank.sum_eq
#print axioms Kasumi.Grid.Integer.Sparse.Tank.read
#print axioms Kasumi.Grid.Integer.Sparse.Tank.illuminated
#print axioms Kasumi.Grid.Integer.Sparse.Tank.locations
#print axioms Kasumi.Grid.Integer.Sparse.Archive.geometry_iff
#print axioms Kasumi.Grid.Integer.Sparse.Tank.at_material
#print axioms Kasumi.Grid.Integer.Sparse.Model.virtual_work
#print axioms Kasumi.Grid.Integer.Sparse.Model.momentum_rate
#print axioms Kasumi.Grid.Integer.Sparse.Model.equation
#print axioms Kasumi.Grid.Integer.Sparse.Benchmark.unpack
#print axioms Kasumi.Grid.Integer.Sparse.Benchmark.reference
