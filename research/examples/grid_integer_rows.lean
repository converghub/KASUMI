import grid_integer_model

namespace Kasumi.Grid.Integer.Sparse

/-! Executable row arithmetic. Arrays are zero-indexed. Entries may be
unsorted, repeated or signed. Row indices and column indices are kept
separate even when their cardinalities happen to coincide. -/

structure Row where
  entries : List (ℕ × ℤ)
  k : ℤ
  r : ℤ
  channel : Fin 4

structure Model where
  T : ℤ
  C : ℤ
  S : ℤ
  L : ℤ
  m2 : Array ℤ
  rows : Array Row

structure Input where
  D : Array ℤ
  V : Array ℤ
  W : Array ℤ
  F : Array ℤ
  G : Array ℤ

structure Output where
  D : Array ℤ
  V : Array ℤ
  R0 : Array ℤ
  R1 : Array ℤ
  R2 : Array ℤ
  heat : Array ℤ
  slope : Array ℤ
  work : ℤ

@[inline] def get (x : Array ℤ) (i : ℕ) : ℤ := x.getD i 0

def vector (n : ℕ) (x : Array ℤ) : Vector (Fin n) := fun i => get x i.val

def total {n : ℕ} (f : Fin n → ℤ) : ℤ :=
  (Array.ofFn f).foldl (·+·) 0

variable {n : ℕ}

theorem get_lt (z : Array ℤ) (i : ℕ) (hi : i < z.size) : get z i = z[i] := by
  rw [get,Array.getD,dif_pos hi]
  rfl

theorem read_ofFn (f : Fin n → ℤ) (i : Fin n) : get (Array.ofFn f) i = f i := by
  rw [get_lt _ _ (by simpa only [Array.size_ofFn] using i.isLt),Array.getElem_ofFn]

theorem vector_ofFn (f : Fin n → ℤ) : vector n (Array.ofFn f) = f :=
  funext (read_ofFn f)

theorem total_eq (f : Fin n → ℤ) : total f = ∑ i, f i := by
  rw [total,← Array.foldl_toList,Array.toList_ofFn,← List.sum_eq_foldl,List.sum_ofFn]

def coefficient (i : ℕ) : List (ℕ × ℤ) → ℤ
  | [] => 0
  | e :: es => (if e.1 = i then e.2 else 0) + coefficient i es

def dot (x : Array ℤ) (s : ℤ) (es : List (ℕ × ℤ)) : ℤ :=
  es.foldl (fun v e => v + e.2 * get x e.1) s

theorem single_column (x : Array ℤ) (e : ℕ × ℤ) (h : e.1 < n) :
    (∑ i : Fin n, (if e.1 = i.val then e.2 else 0) * get x i) = e.2 * get x e.1 := by
  have he (i : Fin n) : e.1 = i.val ↔ (⟨e.1,h⟩ : Fin n) = i := by rw [Fin.ext_iff]
  simp only [ite_mul,zero_mul,he,Finset.sum_ite_eq,Finset.mem_univ,if_true]

theorem dot_eq (x : Array ℤ) (s : ℤ) (es : List (ℕ × ℤ))
    (h : ∀ e ∈ es, e.1 < n) :
    dot x s es = s + ∑ i : Fin n, coefficient i es * get x i := by
  induction es generalizing s with
  | nil => simp [dot,coefficient]
  | cons e es ih =>
    rw [List.forall_mem_cons] at h
    change dot x (s + e.2 * get x e.1) es = _
    rw [ih _ h.2]
    simp only [coefficient,add_mul,Finset.sum_add_distrib,single_column x e h.1,add_assoc]

def scatter (y : ℤ) (z : Array ℤ) (es : List (ℕ × ℤ)) : Array ℤ :=
  es.foldl (fun a e => a.modify e.1 (fun v => v + e.2 * y)) z

theorem scatter_size (y : ℤ) (z : Array ℤ) (es : List (ℕ × ℤ)) :
    (scatter y z es).size = z.size := by
  induction es generalizing z with
  | nil => rfl
  | cons e es ih =>
    change (scatter y (z.modify e.1 (fun v => v + e.2 * y)) es).size = _
    rw [ih,Array.size_modify]

theorem scatter_eq (y : ℤ) (z : Array ℤ) (es : List (ℕ × ℤ)) (i : ℕ) (hi : i < z.size) :
    get (scatter y z es) i = get z i + coefficient i es * y := by
  induction es generalizing z with
  | nil => simp [scatter,coefficient]
  | cons e es ih =>
    change get (scatter y (z.modify e.1 (fun v => v + e.2 * y)) es) i = _
    have hj : i < (z.modify e.1 (fun v => v + e.2 * y)).size := by
      rwa [Array.size_modify]
    rw [ih _ hj,get_lt _ _ hj,Array.getElem_modify,get_lt z i hi,coefficient]
    split <;> ring

end Kasumi.Grid.Integer.Sparse

#print axioms Kasumi.Grid.Integer.Sparse.get_lt
#print axioms Kasumi.Grid.Integer.Sparse.read_ofFn
#print axioms Kasumi.Grid.Integer.Sparse.vector_ofFn
#print axioms Kasumi.Grid.Integer.Sparse.total_eq
#print axioms Kasumi.Grid.Integer.Sparse.single_column
#print axioms Kasumi.Grid.Integer.Sparse.dot_eq
#print axioms Kasumi.Grid.Integer.Sparse.scatter_size
#print axioms Kasumi.Grid.Integer.Sparse.scatter_eq
