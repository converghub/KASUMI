import grid_series_input

namespace Kasumi.Grid.Integer.Sparse

/-! Each velocity gather is shared across the momentum defects and every
entry of the symmetric channel matrices. Both loads use the original units. -/

def seriesForce (s : Series) (j i : ℕ) : ℤ :=
  match j with
  | 0 => get s.F i
  | 1 => get s.G i - get s.F i
  | _ + 2 => 0

def rangeSum (n : ℕ) (f : ℕ → ℚ) : ℚ :=
  (Array.ofFn (fun i : Fin n => f i)).foldl (·+·) 0

theorem rangeSum_eq (n : ℕ) (f : ℕ → ℚ) :
    rangeSum n f = ∑ j ∈ Finset.range n, f j := by
  rw [rangeSum,← Array.foldl_toList,Array.toList_ofFn,← List.sum_eq_foldl,
    List.sum_ofFn,Fin.sum_univ_eq_sum_range]

namespace Model

variable (m : Model) (s : Series) (n : ℕ) (a : ℤ)

def gathered := Array.ofFn fun j : Fin (n+1) => m.applyB (term s.V j)

def seriesImpulse (j : ℕ) (bv : Array ℤ) : Array ℤ :=
  let bd := m.applyB (term s.D j)
  let load := m.applyBT (m.line1 bd bv)
  let next := term s.V (j+1)
  let inertia := m.T^2 * m.C
  let gain := 2 * m.T * m.C * a
  Array.ofFn fun i : m.Col =>
    inertia * get m.m2 i * ((j : ℤ) + 1) * get next i + get load i -
      gain * seriesForce s j i

def seriesSquares (rows : Array (Array ℤ)) : Array ℚ :=
  Array.ofFn fun j : Fin (n+1) => m.normSquared (m.seriesImpulse s a j (term rows j))

variable (hc : m.check = true)

theorem gathered_eq (j : ℕ) (hj : j ≤ n) :
    term (m.gathered s n) j = m.applyB (term s.V j) :=
  term_ofFn _ _ (Nat.lt_succ_of_le hj)

theorem force_eq (j : ℕ) (b : m.Col) :
    seriesForce s j b = Integer.Model.forceCoeff (m.seriesF s) (m.seriesG s) j b := by
  match j with
  | 0 | 1 | _ + 2 => rfl

theorem traction_eq (j : ℕ) :
    vector m.rows.size (m.line1 (m.applyB (term s.D j)) (m.applyB (term s.V j))) =
      (m.dense hc).traction (m.seriesD s) (m.seriesV s) j := by
  rw [line1,vector_ofFn]
  funext b
  rw [m.read_B hc,m.read_B hc]
  rfl

theorem seriesImpulse_eq (j : ℕ) :
    vector m.m2.size (m.seriesImpulse s a j (m.applyB (term s.V j))) =
      (m.dense hc).impulse a (m.seriesD s) (m.seriesV s) (m.seriesF s) (m.seriesG s) j := by
  dsimp only [seriesImpulse]
  rw [vector_ofFn]
  funext b
  rw [m.read_BT hc,m.traction_eq s hc,m.force_eq]
  rfl

theorem seriesSquares_eq (j : ℕ) (hj : j ≤ n) :
    (m.seriesSquares s n a (m.gathered s n)).getD j 0 =
      (m.dense hc).cost
        ((m.dense hc).impulse a (m.seriesD s) (m.seriesV s) (m.seriesF s) (m.seriesG s) j) := by
  rw [seriesSquares,array_at _ _ _ (Nat.lt_succ_of_le hj)]
  dsimp only
  rw [m.gathered_eq s n j hj,m.normSquared_eq _ hc,m.seriesImpulse_eq s a hc]

end Model
end Kasumi.Grid.Integer.Sparse

#print axioms Kasumi.Grid.Integer.Sparse.rangeSum_eq
#print axioms Kasumi.Grid.Integer.Sparse.Model.gathered_eq
#print axioms Kasumi.Grid.Integer.Sparse.Model.force_eq
#print axioms Kasumi.Grid.Integer.Sparse.Model.traction_eq
#print axioms Kasumi.Grid.Integer.Sparse.Model.seriesImpulse_eq
#print axioms Kasumi.Grid.Integer.Sparse.Model.seriesSquares_eq
