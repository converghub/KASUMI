import grid_series_cross

namespace Kasumi.Grid.Integer.Sparse.Model

/-! Only i ≤ j needs a traversal of the mesh. The table is at most
quadratic in the degree, independent of the number of faces or cells. -/

variable (m : Model) (s : Series) (n : ℕ) (a : ℤ)

abbrev Pairs := Array (Array (Array ℤ))

def upperPairs (rows : Array (Array ℤ)) : Pairs :=
  let indices := m.lines
  Array.ofFn fun i : Fin n =>
    let x := term rows i
    Array.ofFn fun j : Fin n =>
      if i.val ≤ j.val then m.products indices x (term rows j) else #[]

def pairAt (table : Pairs) (i j : ℕ) (k : Fin 4) : ℤ :=
  get (term (table.getD (min i j) #[]) (max i j)) k

def losses (table : Pairs) : Array ℚ :=
  let den : ℚ := ((2*m.T^2*m.C*m.S*m.L*m.S:ℤ):ℚ) * a^2
  Array.ofFn fun k : Fin 4 =>
    (rangeSum n fun i => rangeSum n fun j =>
      (pairAt table i j k:ℚ) / ((i:ℚ)+j+1)) / den

variable (hc : m.check = true)

theorem pairs_upper (i j : ℕ) (ij : i ≤ j) (hj : j < n) (k : Fin 4) :
    get (term ((m.upperPairs n (m.gathered s n)).getD i #[]) j) k =
      (m.dense hc).moment (m.seriesV s i) (m.seriesV s j) k := by
  have hi := ij.trans_lt hj
  dsimp only [upperPairs]
  rw [array_at _ _ _ hi,term_ofFn _ _ hj]
  dsimp only
  rw [if_pos ij,m.gathered_eq s n i hi.le,m.gathered_eq s n j hj.le,m.products_eq hc]
  rfl

theorem pairAt_eq (i j : ℕ) (hi : i < n) (hj : j < n) (k : Fin 4) :
    pairAt (m.upperPairs n (m.gathered s n)) i j k =
      (m.dense hc).moment (m.seriesV s i) (m.seriesV s j) k := by
  rw [pairAt,m.pairs_upper s n hc _ _
    ((min_le_left i j).trans (le_max_left i j)) (max_lt hi hj)]
  rcases le_total i j with h | h
  · rw [min_eq_left h,max_eq_right h]
  rw [min_eq_right h,max_eq_left h,Integer.Model.moment,Integer.Model.moment]
  refine Finset.sum_congr rfl fun b _ => ?_
  split
  · ring
  rfl

theorem losses_eq (k : Fin 4) :
    (m.losses n a (m.upperPairs n (m.gathered s n))).getD k 0 =
      (m.dense hc).gramValue a (m.seriesV s) n k := by
  dsimp only [losses]
  rw [array_at _ _ _ k.isLt,Integer.Model.gramValue]
  refine congrArg (· / _) ?_
  rw [rangeSum_eq]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [rangeSum_eq]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [m.pairAt_eq s n hc i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)]

end Kasumi.Grid.Integer.Sparse.Model

#print axioms Kasumi.Grid.Integer.Sparse.Model.pairs_upper
#print axioms Kasumi.Grid.Integer.Sparse.Model.pairAt_eq
#print axioms Kasumi.Grid.Integer.Sparse.Model.losses_eq
