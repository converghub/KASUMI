import grid_series_impulse

namespace Kasumi.Grid.Integer.Sparse.Model

/-! Scatter every signed cross product to exactly one of the four
dissipative channels. All channels share the same traversal. -/

variable (m : Model)

@[inline] def addProduct (x y z : Array ℤ) (b : m.Line) : Array ℤ :=
  let v := m.rows[b].r * get x b * get y b
  if v = 0 then z else z.modify m.rows[b].channel.val (· + v)

def products (indices : Array m.Line) (x y : Array ℤ) : Array ℤ :=
  indices.foldl (m.addProduct x y) (Array.replicate 4 0)

def lines := Array.ofFn (id : m.Line → m.Line)

theorem addProduct_size (x y z : Array ℤ) (b : m.Line) :
    (m.addProduct x y z b).size = z.size := by
  dsimp only [addProduct]
  split
  · rfl
  rw [Array.size_modify]

theorem addProduct_eq (x y z : Array ℤ) (b : m.Line) (k : Fin 4) (hz : z.size = 4) :
    get (m.addProduct x y z b) k =
      get z k + (if m.rows[b].channel = k then m.rows[b].r * get x b * get y b else 0) := by
  dsimp only [addProduct]
  have hk : k.val < z.size := hz.symm ▸ k.isLt
  split
  · rename_i h
    rw [h,ite_self,add_zero]
  rw [get_lt _ _ (by rwa [Array.size_modify]),Array.getElem_modify,get_lt _ _ hk]
  simp only [Fin.ext_iff]
  split <;> simp

theorem products_fold (x y z : Array ℤ) (bs : List m.Line) (k : Fin 4) (hz : z.size = 4) :
    get (bs.foldl (m.addProduct x y) z) k = get z k +
      (bs.map fun b : m.Line => if m.rows[b].channel = k then m.rows[b].r * get x b * get y b
        else 0).sum := by
  induction bs generalizing z with
  | nil => simp
  | cons b bs ih =>
    have h : (m.addProduct x y z b).size = 4 := (m.addProduct_size _ _ _ _).trans hz
    rw [List.foldl_cons,ih _ h,m.addProduct_eq _ _ _ _ _ hz,List.map_cons,List.sum_cons,
      add_assoc]

theorem products_eq (hc : m.check = true) (x y : Array ℤ) (k : Fin 4) :
    get (m.products m.lines (m.applyB x) (m.applyB y)) k =
      (m.dense hc).moment (vector m.m2.size x) (vector m.m2.size y) k := by
  have hz : (Array.replicate 4 (0:ℤ)).size = 4 := Array.size_replicate
  have hk : k.val < (Array.replicate 4 (0:ℤ)).size := hz.symm ▸ k.isLt
  rw [products,lines,← Array.foldl_toList,Array.toList_ofFn,m.products_fold _ _ _ _ _ hz,
    get_lt _ _ hk,Array.getElem_replicate,zero_add,List.map_ofFn,List.sum_ofFn,
    Integer.Model.moment]
  apply Finset.sum_congr rfl
  intro b _
  dsimp only [id,Function.comp_apply]
  rw [m.read_B hc,m.read_B hc]
  rfl

end Kasumi.Grid.Integer.Sparse.Model

#print axioms Kasumi.Grid.Integer.Sparse.Model.addProduct_size
#print axioms Kasumi.Grid.Integer.Sparse.Model.addProduct_eq
#print axioms Kasumi.Grid.Integer.Sparse.Model.products_fold
#print axioms Kasumi.Grid.Integer.Sparse.Model.products_eq
