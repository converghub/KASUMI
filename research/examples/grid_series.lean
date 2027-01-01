import grid_series_gram

namespace Kasumi.Grid.Integer.Sparse.Model

/-! All divisions of signed moments are exact. Only the nonnegative
square roots for the defect budget are rounded, toward larger values.
The evaluation is a pure function of one finite input and a precision. -/

variable (m : Model) (s : Series) (n : ℕ) (a : ℤ) (bits : ℕ)

def evaluate : Evaluation :=
  let rows := m.gathered s n
  let q := m.seriesSquares s n a rows
  { cost := rangeSum (n+1) fun j => upper bits (q.getD j 0) / (a*((j:ℚ)+1))
    gram := m.losses n a (m.upperPairs n rows)
    squares := q }

theorem evaluation_shape :
    (m.evaluate s n a bits).gram.size = 4 ∧ (m.evaluate s n a bits).squares.size = n+1 := by
  simp only [evaluate,losses,seriesSquares,Array.size_ofFn,and_self]

variable (hc : m.check = true)

theorem evaluation_squares (j : ℕ) (hj : j ≤ n) :
    (m.evaluate s n a bits).squares.getD j 0 =
      (m.dense hc).cost
        ((m.dense hc).impulse a (m.seriesD s) (m.seriesV s) (m.seriesF s) (m.seriesG s) j) :=
  m.seriesSquares_eq s n a hc j hj

theorem evaluation_loss (k : Fin 4) :
    (m.evaluate s n a bits).gram.getD k 0 =
      (m.dense hc).gramValue a (m.seriesV s) n k :=
  m.losses_eq s n a hc k

theorem evaluation_cost :
    (m.evaluate s n a bits).cost =
      ∑ j ∈ Finset.range (n+1),
        upper bits ((m.evaluate s n a bits).squares.getD j 0) / (a*((j:ℚ)+1)) :=
  rangeSum_eq (n+1) (fun j =>
    upper bits ((m.evaluate s n a bits).squares.getD j 0) / (a*((j:ℚ)+1)))

noncomputable def curveCoeff :=
  (m.dense hc).coefficient a (m.seriesD s) (m.seriesV s)

theorem beyond (hs : m.seriesCheck s n = true) :
    m.curveCoeff s a hc (n+1) = 0 := by
  have p := m.seriesValid s n hs
  simp [curveCoeff,Integer.Model.coefficient,p.beyondD,p.beyondV,scaled,
    Prod.ext_iff,funext_iff]

theorem exactMotion (hs : m.seriesCheck s n = true) (j : ℕ) (hj : j ≤ n) :
    (Mesh.Polynomial.defect (m.dense hc).mesh (m.dense hc).h (m.curveCoeff s a hc)
      ((m.dense hc).endpoint (m.seriesF s)) ((m.dense hc).endpoint (m.seriesG s)) j).1 = 0 :=
  (m.dense hc).defect_first _ _ _ _ _ _ ((m.seriesValid s n hs).derivative j hj)

theorem gram_eq (hs : m.seriesCheck s n = true) (k : Fin 4) :
    Mesh.Polynomial.gram (m.dense hc).mesh (m.dense hc).h n (m.curveCoeff s a hc) k =
      ((m.evaluate s n a bits).gram.getD k 0 : ℝ) := by
  rw [m.evaluation_loss s n a bits hc k]
  exact (m.dense hc).gram_short _ _ _ _ _ (m.seriesValid s n hs).terminal

theorem cost_le (hs : m.seriesCheck s n = true) (ha : 0 < a) :
    Mesh.Polynomial.cost (m.dense hc).mesh (m.dense hc).h n (m.curveCoeff s a hc)
      ((m.dense hc).endpoint (m.seriesF s)) ((m.dense hc).endpoint (m.seriesG s)) ≤
      ((m.evaluate s n a bits).cost:ℝ) := by
  rw [m.evaluation_cost]
  refine (m.dense hc).step_cost_le _ _ _ _ _ _ ha (m.seriesValid s n hs).derivative
    (fun j => upper bits ((m.evaluate s n a bits).squares.getD j 0)) ?_ ?_
  · intro j _
    unfold upper
    positivity
  intro j hj
  rw [← m.evaluation_squares s n a bits hc j hj]
  let q := (m.evaluate s n a bits).squares.getD j 0
  exact (upper_le bits q (ceilRoot ⌈q * ((2:ℚ)^bits)^2⌉₊)).mp le_rfl

end Kasumi.Grid.Integer.Sparse.Model

#print axioms Kasumi.Grid.Integer.Sparse.Model.evaluation_shape
#print axioms Kasumi.Grid.Integer.Sparse.Model.evaluation_squares
#print axioms Kasumi.Grid.Integer.Sparse.Model.evaluation_loss
#print axioms Kasumi.Grid.Integer.Sparse.Model.evaluation_cost
#print axioms Kasumi.Grid.Integer.Sparse.Model.beyond
#print axioms Kasumi.Grid.Integer.Sparse.Model.exactMotion
#print axioms Kasumi.Grid.Integer.Sparse.Model.gram_eq
#print axioms Kasumi.Grid.Integer.Sparse.Model.cost_le
