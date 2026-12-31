import grid_integer_rows

namespace Kasumi.Grid.Integer.Sparse.Model

/-! The column-bound check is needed for the gather. The scatter identity
holds at every valid output index, even before this check. -/

variable (m : Model)

abbrev Col := Fin m.m2.size
abbrev Line := Fin m.rows.size

def check : Bool :=
  decide (0 < m.T ∧ 0 < m.C ∧ 0 < m.S ∧ 0 < m.L) &&
  m.m2.all (fun z => decide (0 < z)) &&
  m.rows.all (fun r => decide (0 ≤ r.k ∧ 0 ≤ r.r) &&
    r.entries.all (fun e => decide (e.1 < m.m2.size)))

def accept (a : Input) : Bool :=
  decide (a.D.size = m.m2.size ∧ a.V.size = m.m2.size ∧ a.W.size = m.m2.size ∧
    a.F.size = m.m2.size ∧ a.G.size = m.m2.size)

structure Valid : Prop where
  time : 0 < m.T
  scale : 0 < m.C
  unit : 0 < m.S
  volume : 0 < m.L
  mass : ∀ i : m.Col, 0 < get m.m2 i
  elastic : ∀ j : m.Line, 0 ≤ m.rows[j].k
  dissipative : ∀ j : m.Line, 0 ≤ m.rows[j].r
  bounded : ∀ j : m.Line, ∀ e ∈ m.rows[j].entries, e.1 < m.m2.size

theorem valid (hc : m.check = true) : m.Valid := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,Array.all_eq_true,List.all_eq_true] at hc
  obtain ⟨⟨⟨ht,hc,hs,hl⟩,hm⟩,hr⟩ := hc
  exact ⟨ht,hc,hs,hl,fun i => by rw [get_lt _ _ i.isLt]; exact hm _ i.isLt,
    fun j => (hr _ j.isLt).1.1,fun j => (hr _ j.isLt).1.2,fun j => (hr _ j.isLt).2⟩

theorem accepted (a : Input) (ha : m.accept a = true) :
    a.D.size = m.m2.size ∧ a.V.size = m.m2.size ∧ a.W.size = m.m2.size ∧
    a.F.size = m.m2.size ∧ a.G.size = m.m2.size := of_decide_eq_true ha

def dense (hc : m.check = true) : Integer.Model m.Col m.Line where
  T := m.T
  C := m.C
  S := m.S
  L := m.L
  m2 := vector m.m2.size m.m2
  B j i := coefficient i m.rows[j].entries
  k j := m.rows[j].k
  r j := m.rows[j].r
  channel j := m.rows[j].channel
  time := (m.valid hc).time
  scale := (m.valid hc).scale
  unit := (m.valid hc).unit
  volume := (m.valid hc).volume
  positive := (m.valid hc).mass
  elastic := (m.valid hc).elastic
  dissipative := (m.valid hc).dissipative

def data (a : Input) : Integer.Input m.Col where
  D := vector m.m2.size a.D
  V := vector m.m2.size a.V
  W := vector m.m2.size a.W
  F := vector m.m2.size a.F
  G := vector m.m2.size a.G

def applyB (x : Array ℤ) := Array.ofFn fun j : m.Line => dot x 0 m.rows[j].entries

theorem applyB_size (x : Array ℤ) : (m.applyB x).size = m.rows.size :=
  Array.size_ofFn

theorem applyB_eq (hc : m.check = true) (x : Array ℤ) :
    vector m.rows.size (m.applyB x) = (m.dense hc).row (vector m.m2.size x) := by
  rw [applyB,vector_ofFn]
  funext j
  rw [dot_eq x 0 _ ((m.valid hc).bounded j),zero_add]
  rfl

@[inline] def addRow (y z : Array ℤ) (j : m.Line) :=
  scatter (get y j) z m.rows[j].entries

def applyBT (y : Array ℤ) : Array ℤ :=
  (Array.ofFn (id : m.Line → m.Line)).foldl (m.addRow y) (Array.replicate m.m2.size 0)

theorem addRows_size (y z : Array ℤ) (js : List m.Line) :
    (js.foldl (m.addRow y) z).size = z.size := by
  induction js generalizing z with
  | nil => rfl
  | cons j js ih => rw [List.foldl_cons,ih,addRow,scatter_size]

theorem addRows_eq (y z : Array ℤ) (js : List m.Line) (i : ℕ) (hi : i < z.size) :
    get (js.foldl (m.addRow y) z) i =
    get z i + (js.map fun j : m.Line => coefficient i m.rows[j].entries * get y j).sum := by
  induction js generalizing z with
  | nil => simp
  | cons j js ih =>
    have hj : i < (m.addRow y z j).size := by rwa [addRow,scatter_size]
    rw [List.foldl_cons,ih _ hj,addRow,scatter_eq _ _ _ i hi,List.map_cons,List.sum_cons,
      add_assoc]

theorem applyBT_size (y : Array ℤ) : (m.applyBT y).size = m.m2.size := by
  rw [applyBT,← Array.foldl_toList,addRows_size,Array.size_replicate]

theorem applyBT_eq (hc : m.check = true) (y : Array ℤ) :
    vector m.m2.size (m.applyBT y) = (m.dense hc).adj (vector m.rows.size y) := by
  funext i
  have hi : i.val < (Array.replicate m.m2.size (0:ℤ)).size := by
    rw [Array.size_replicate]
    exact i.isLt
  rw [vector,applyBT,← Array.foldl_toList,Array.toList_ofFn,addRows_eq _ _ _ _ _ hi,
    get_lt _ _ hi,Array.getElem_replicate,zero_add,List.map_ofFn,List.sum_ofFn]
  rfl

end Kasumi.Grid.Integer.Sparse.Model

#print axioms Kasumi.Grid.Integer.Sparse.Model.valid
#print axioms Kasumi.Grid.Integer.Sparse.Model.accepted
#print axioms Kasumi.Grid.Integer.Sparse.Model.applyB_size
#print axioms Kasumi.Grid.Integer.Sparse.Model.applyB_eq
#print axioms Kasumi.Grid.Integer.Sparse.Model.addRows_size
#print axioms Kasumi.Grid.Integer.Sparse.Model.addRows_eq
#print axioms Kasumi.Grid.Integer.Sparse.Model.applyBT_size
#print axioms Kasumi.Grid.Integer.Sparse.Model.applyBT_eq
