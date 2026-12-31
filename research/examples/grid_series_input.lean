import grid_integer
import grid_units

namespace Kasumi.Grid.Integer.Sparse

/-! One reconstructed step in the variable t/h. Both arrays have n+1
entries. The final velocity coefficient must be zero, so the derivative of
the displacement polynomial has the required degree. -/

structure Series where
  D : Array (Array ℤ)
  V : Array (Array ℤ)
  F : Array ℤ
  G : Array ℤ

structure Evaluation where
  cost : ℚ
  gram : Array ℚ
  squares : Array ℚ

@[inline] def term (xs : Array (Array ℤ)) (j : ℕ) := xs.getD j #[]

theorem array_at {α : Type} {n : ℕ} (f : Fin n → α) (d : α) (j : ℕ) (hj : j < n) :
    (Array.ofFn f).getD j d = f ⟨j,hj⟩ := by
  rw [Array.getD,dif_pos (by rwa [Array.size_ofFn])]
  exact Array.getElem_ofFn _

theorem term_ofFn {n : ℕ} (f : Fin n → Array ℤ) (j : ℕ) (hj : j < n) :
    term (Array.ofFn f) j = f ⟨j, hj⟩ :=
  array_at _ _ _ hj

theorem term_outside (xs : Array (Array ℤ)) (j : ℕ) (hj : xs.size ≤ j) :
    term xs j = #[] := by
  rw [term, Array.getD, dif_neg (not_lt.mpr hj)]

theorem vector_empty (n : ℕ) : vector n #[] = 0 := by
  funext i
  simp [vector, get, Array.getD]

namespace Model

variable (m : Model) (s : Series) (n : ℕ)

def seriesD (j : ℕ) := vector m.m2.size (term s.D j)
def seriesV (j : ℕ) := vector m.m2.size (term s.V j)
def seriesF := vector m.m2.size s.F
def seriesG := vector m.m2.size s.G

def seriesCheck : Bool :=
  decide (s.D.size = n+1 ∧ s.V.size = n+1 ∧
    s.F.size = m.m2.size ∧ s.G.size = m.m2.size) &&
  (Array.range (n+1)).all fun j =>
    let d := term s.D j
    let v := term s.V j
    let next := term s.D (j+1)
    decide (d.size = m.m2.size ∧ v.size = m.m2.size) &&
    (Array.range m.m2.size).all (fun i => decide (((j:ℤ)+1) * get next i = get v i))

structure SeriesValid : Prop where
  countD : s.D.size = n+1
  countV : s.V.size = n+1
  left : s.F.size = m.m2.size
  right : s.G.size = m.m2.size
  sizeD : ∀ j ≤ n, (term s.D j).size = m.m2.size
  sizeV : ∀ j ≤ n, (term s.V j).size = m.m2.size
  derivative : ∀ j ≤ n, ∀ b, ((j:ℤ)+1) * m.seriesD s (j+1) b = m.seriesV s j b
  terminal : m.seriesV s n = 0
  beyondD : m.seriesD s (n+1) = 0
  beyondV : m.seriesV s (n+1) = 0

theorem seriesValid (hs : m.seriesCheck s n = true) : m.SeriesValid s n := by
  simp only [seriesCheck, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true,
    Array.getElem_range] at hs
  simp only [Array.size_range,Nat.lt_succ_iff] at hs
  obtain ⟨⟨hd,hv,hf,hg⟩,ok⟩ := hs
  have d : m.seriesD s (n+1) = 0 := by
    rw [seriesD,term_outside _ _ hd.le,vector_empty]
  have v : m.seriesV s (n+1) = 0 := by
    rw [seriesV,term_outside _ _ hv.le,vector_empty]
  have der : ∀ j ≤ n, ∀ b, ((j:ℤ)+1) * m.seriesD s (j+1) b = m.seriesV s j b :=
    fun j hj b => (ok j hj).2 b.val b.isLt
  refine ⟨hd,hv,hf,hg,fun j hj => (ok j hj).1.1,fun j hj => (ok j hj).1.2,der,?_,d,v⟩
  funext b
  rw [← der n le_rfl, d, Pi.zero_apply, mul_zero]

theorem seriesCheck_iff : m.seriesCheck s n = true ↔ m.SeriesValid s n := by
  refine ⟨m.seriesValid s n, fun p => ?_⟩
  simp only [seriesCheck, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true,
    Array.getElem_range]
  simp only [Array.size_range,Nat.lt_succ_iff]
  exact ⟨⟨p.countD,p.countV,p.left,p.right⟩,fun j hj =>
    ⟨⟨p.sizeD j hj,p.sizeV j hj⟩,fun i hi => p.derivative j hj ⟨i,hi⟩⟩⟩

end Model
end Kasumi.Grid.Integer.Sparse

#print axioms Kasumi.Grid.Integer.Sparse.array_at
#print axioms Kasumi.Grid.Integer.Sparse.term_ofFn
#print axioms Kasumi.Grid.Integer.Sparse.term_outside
#print axioms Kasumi.Grid.Integer.Sparse.vector_empty
#print axioms Kasumi.Grid.Integer.Sparse.Model.seriesValid
#print axioms Kasumi.Grid.Integer.Sparse.Model.seriesCheck_iff
