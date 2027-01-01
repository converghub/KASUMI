import grid_integer_sparse

namespace Kasumi.Grid.Integer.Sparse.Model

/-! The executable step uses three gathers and three scatters. The two
thermal arrays store row sums before multiplying by the common unit.
No division, dense matrix or reference solution is used by run. -/

variable (m : Model)

def centerD (a : Input) : Array ℤ :=
  Array.ofFn fun i : m.Col => 2 * get a.D i + get a.W i

def delta (a : Input) : Array ℤ :=
  Array.ofFn fun i : m.Col => 2 * (get a.W i - get a.V i)

def line0 (bc bw : Array ℤ) : Array ℤ :=
  Array.ofFn fun j : m.Line => m.rows[j].k * get bc j + m.rows[j].r * get bw j

def line1 (bw bd : Array ℤ) : Array ℤ :=
  Array.ofFn fun j : m.Line => 2 * m.rows[j].k * get bw j + m.rows[j].r * get bd j

def line2 (bd : Array ℤ) : Array ℤ :=
  Array.ofFn fun j : m.Line => m.rows[j].k * get bd j

def residual0 (a : Input) (dv p : Array ℤ) : Array ℤ :=
  Array.ofFn fun i : m.Col =>
    m.T^2*m.C*get m.m2 i*get dv i + get p i - m.T*m.C*(get a.F i + get a.G i)

def residual1 (a : Input) (p : Array ℤ) : Array ℤ :=
  Array.ofFn fun i : m.Col =>
    get p i - 2*m.T*m.C*(get a.G i - get a.F i)

def thermal (b : Array ℤ) : Array ℤ :=
  Array.ofFn fun c : Fin 4 => total fun j : m.Line =>
    if m.rows[j].channel = c then m.rows[j].r * (get b j)^2 else 0

def run (a : Input) : Output :=
  let dv := m.delta a
  let bc := m.applyB (m.centerD a)
  let bw := m.applyB a.W
  let bd := m.applyB dv
  let z := m.residual0 a dv (m.applyBT (m.line0 bc bw))
  { D := Array.ofFn fun i : m.Col => get a.D i + get a.W i
    V := Array.ofFn fun i : m.Col => 2 * get a.W i - get a.V i
    R0 := z
    R1 := m.residual1 a (m.applyBT (m.line1 bw bd))
    R2 := m.applyBT (m.line2 bd)
    heat := m.thermal bw
    slope := m.thermal bd
    work := total fun i : m.Col => get z i * get a.W i }

structure Shape (o : Output) : Prop where
  D : o.D.size = m.m2.size
  V : o.V.size = m.m2.size
  R0 : o.R0.size = m.m2.size
  R1 : o.R1.size = m.m2.size
  R2 : o.R2.size = m.m2.size
  heat : o.heat.size = 4
  slope : o.slope.size = 4

theorem output_shape (a : Input) : m.Shape (m.run a) := by
  constructor <;>
    simp only [run,residual0,residual1,thermal,Array.size_ofFn,applyBT_size]

variable (hc : m.check = true) (a : Input)

theorem read_B (x : Array ℤ) (j : m.Line) :
    get (m.applyB x) j = (m.dense hc).row (vector m.m2.size x) j :=
  congrFun (m.applyB_eq hc x) j

theorem line0_eq : vector m.rows.size (m.line0 (m.applyB (m.centerD a)) (m.applyB a.W)) =
    (m.dense hc).line0 (m.data a) := by
  rw [line0,vector_ofFn]
  funext j
  rw [m.read_B hc,m.read_B hc,centerD,vector_ofFn]
  rfl

theorem line1_eq : vector m.rows.size (m.line1 (m.applyB a.W) (m.applyB (m.delta a))) =
    (m.dense hc).line1 (m.data a) := by
  rw [line1,vector_ofFn]
  funext j
  rw [m.read_B hc,m.read_B hc,delta,vector_ofFn]
  rfl

theorem line2_eq : vector m.rows.size (m.line2 (m.applyB (m.delta a))) =
    (m.dense hc).line2 (m.data a) := by
  rw [line2,vector_ofFn]
  funext j
  rw [m.read_B hc,delta,vector_ofFn]
  rfl

theorem read_BT (y : Array ℤ) (i : m.Col) :
    get (m.applyBT y) i = (m.dense hc).adj (vector m.rows.size y) i :=
  congrFun (m.applyBT_eq hc y) i

theorem R0_eq : vector m.m2.size (m.run a).R0 = (m.dense hc).R0 (m.data a) := by
  dsimp only [run,residual0]
  rw [vector_ofFn]
  funext i
  rw [m.read_BT hc,m.line0_eq,delta,read_ofFn]
  rfl

theorem R1_eq : vector m.m2.size (m.run a).R1 = (m.dense hc).R1 (m.data a) := by
  dsimp only [run,residual1]
  rw [vector_ofFn]
  funext i
  rw [m.read_BT hc,m.line1_eq]
  rfl

theorem R2_eq : vector m.m2.size (m.run a).R2 = (m.dense hc).R2 (m.data a) := by
  dsimp only [run]
  rw [m.applyBT_eq hc,m.line2_eq]
  rfl

theorem thermal_eq (x : Array ℤ) : vector 4 (m.thermal (m.applyB x)) =
    (m.dense hc).heat (vector m.m2.size x) := by
  rw [thermal,vector_ofFn]
  funext c
  rw [total_eq]
  apply Finset.sum_congr rfl
  intro j _
  rw [m.read_B hc]
  rfl

theorem work_eq : (m.run a).work = (m.dense hc).work (m.data a) := by
  change total (fun i : m.Col => get (m.run a).R0 i * get a.W i) = _
  rw [total_eq,Integer.Model.work,← m.R0_eq]
  rfl

theorem nextD_eq : vector m.m2.size (m.run a).D = (m.data a).D + (m.data a).W := by
  dsimp only [run]
  rw [vector_ofFn]
  rfl

theorem nextV_eq : vector m.m2.size (m.run a).V = (m.data a).nextV := by
  dsimp only [run]
  rw [vector_ofFn]
  rfl

theorem heat_eq : vector 4 (m.run a).heat = (m.dense hc).heat (m.data a).W :=
  m.thermal_eq hc _

theorem slope_eq : vector 4 (m.run a).slope = (m.dense hc).heat (m.data a).delta := by
  dsimp only [run]
  rw [m.thermal_eq hc,delta,vector_ofFn]
  rfl

end Kasumi.Grid.Integer.Sparse.Model

#print axioms Kasumi.Grid.Integer.Sparse.Model.output_shape
#print axioms Kasumi.Grid.Integer.Sparse.Model.read_B
#print axioms Kasumi.Grid.Integer.Sparse.Model.line0_eq
#print axioms Kasumi.Grid.Integer.Sparse.Model.line1_eq
#print axioms Kasumi.Grid.Integer.Sparse.Model.line2_eq
#print axioms Kasumi.Grid.Integer.Sparse.Model.read_BT
#print axioms Kasumi.Grid.Integer.Sparse.Model.R0_eq
#print axioms Kasumi.Grid.Integer.Sparse.Model.R1_eq
#print axioms Kasumi.Grid.Integer.Sparse.Model.R2_eq
#print axioms Kasumi.Grid.Integer.Sparse.Model.thermal_eq
#print axioms Kasumi.Grid.Integer.Sparse.Model.work_eq
#print axioms Kasumi.Grid.Integer.Sparse.Model.nextD_eq
#print axioms Kasumi.Grid.Integer.Sparse.Model.nextV_eq
#print axioms Kasumi.Grid.Integer.Sparse.Model.heat_eq
#print axioms Kasumi.Grid.Integer.Sparse.Model.slope_eq
