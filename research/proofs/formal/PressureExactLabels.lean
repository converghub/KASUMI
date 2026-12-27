import PressureExactInput

/-! Finite component labels by repeated endpoint unions. The proof needs only the two implications for equal endpoint labels and constant null vectors. -/
namespace Kasumi.PressureExact
open PressureWork
variable {V E : Type*}

structure Labels (a : Data V E) where
  label : V → V
  edge : ∀ e, label (a.src e)=label (a.dst e)
  constant : ∀ h : Vec V, (∀ e, h (a.src e)=h (a.dst e)) →
    ∀ i j, label i=label j → h i=h j

structure Groups (n : ℕ) where
  get : Fin n → Fin n
  count : ℕ

variable {n : ℕ} (a : Data (Fin n) E)

def groups (f : Fin n → Fin n) : Groups n :=
  let table := Array.ofFn f
  ⟨fun i => table[i.val]'(by rw [Array.size_ofFn];exact i.isLt),n⟩

theorem groups_read (f : Fin n → Fin n) : (groups f).get=f := by
  funext i
  simp [groups]

def coalesce (f : Fin n → Fin n) (e : E) (i : Fin n) :=
  if f i=f (a.src e) then f (a.dst e) else f i

def mergeAll : List E → Groups n
  | [] => groups id
  | e::es => groups (coalesce a (mergeAll es).get e)

theorem merge_edge (es : List E) (e : E) (he : e ∈ es) :
    (mergeAll a es).get (a.src e) = (mergeAll a es).get (a.dst e) := by
  induction es with
  | nil => cases he
  | cons f es ih =>
    rw [mergeAll,groups_read]
    rcases List.mem_cons.mp he with rfl|h
    · simp [coalesce]
    simp only [coalesce,ih h]

theorem merge_constant (h : Vec (Fin n)) (he : ∀ e, h (a.src e)=h (a.dst e))
    (es : List E) (i j : Fin n)
    (hs : (mergeAll a es).get i = (mergeAll a es).get j) : h i=h j := by
  induction es generalizing i j with
  | nil =>
    rw [mergeAll,groups_read] at hs
    exact congrArg h hs
  | cons e es ih =>
    rw [mergeAll,groups_read] at hs
    unfold coalesce at hs
    split_ifs at hs with hi hj hj
    · exact (ih _ _ hi).trans (ih _ _ hj).symm
    · exact (ih _ _ hi).trans ((he e).trans (ih _ _ hs))
    · exact (ih _ _ hs).trans ((he e).symm.trans (ih _ _ hj).symm)
    exact ih _ _ hs

def classify {n m : ℕ} (a : Data (Fin n) (Fin m)) : Labels a :=
  ⟨(mergeAll a (List.finRange m)).get,
    fun e => merge_edge a _ e (List.mem_finRange e),
    fun h he => merge_constant a h he _⟩

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.groups_read
#print axioms Kasumi.PressureExact.merge_edge
#print axioms Kasumi.PressureExact.merge_constant
