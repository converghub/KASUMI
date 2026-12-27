import WindowPrune

/-! Every retained hole needs two distinct tags in the original input.
The tags distinguish the two orientations, even at a common value. -/
namespace Kasumi.Window
open RawRank Buried Buried.Hermite PressureScan Condition Fiber
variable {U V : List ℝ} {B : List Span} {l u : ℚ}
variable {a : Buried.Range} {o : PressureScan.Data} {A : Train a} {x y : ℝ}
variable {m n : ℕ} {I : Span}

def tags (B : List Span) :=
  B.map (fun v => Event.high v.1) ++ B.map (fun v => Event.low v.2)

def events (P : Pol) (B : List Span) :=
  (rows P B false ++ rows P B true).map (fun v => v.2.extra)

theorem distinct {v w : Span} (h : Apart v w) : v.1≠w.1 ∧ v.2≠w.2 := by
  constructor
  · intro he
    rcases le_total w.2 v.2 with h'|h'
    · exact h.1 ⟨he.le,h'⟩
    exact h.2 ⟨he.ge,h'⟩
  intro he
  rcases le_total v.1 w.1 with h'|h'
  · exact h.1 ⟨h',he.ge⟩
  exact h.2 ⟨h',he.le⟩

theorem no_duplicate (B : List Span) : (tags (prune B)).Nodup := by
  unfold tags List.Nodup
  rw [List.pairwise_append,List.pairwise_map,List.pairwise_map]
  refine ⟨(apart B).imp ?_,(apart B).imp ?_,?_⟩
  · exact fun h he => (distinct h).1 (Event.high.inj he)
  · exact fun h he => (distinct h).2 (Event.low.inj he)
  intro a ha b hb
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hb
  simp

theorem paired {v w : Row} (h : Rule.omitOpen l u∈tableCell B v w) :
    (v.2.extra = .high l ∧ w.2.extra = .low u) ∨
    (w.2.extra = .high l ∧ v.2.extra = .low u) := by
  unfold tableCell constrain pairRules at h
  split_ifs at h <;> simp at h
  cases hv : v.2.extra <;> cases hw : w.2.extra <;>
    simp [hv,hw,either] at h ⊢ <;> tauto

theorem supplied {P : Pol} (h : Rule.omitOpen l u ∈ table P B) :
    Event.high l ∈ events P B ∧ Event.low u ∈ events P B := by
  obtain ⟨v,hv,hr⟩ := List.mem_flatMap.mp h
  obtain ⟨w,hw,hs⟩ := List.mem_flatMap.mp hr
  have h1 : v.2.extra∈events P B := List.mem_map.mpr ⟨v,List.mem_append_left _ hv,rfl⟩
  have h2 : w.2.extra∈events P B := List.mem_map.mpr ⟨w,List.mem_append_right _ hw,rfl⟩
  rcases paired hs with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact ⟨ha ▸ h1,hb ▸ h2⟩
  exact ⟨ha ▸ h2,hb ▸ h1⟩

def stock (P : Pol) (B : List Span) := prune (holes (table P B))

theorem inventory (P : Pol) (B : List Span) : tags (stock P B) ⊆ events P B := by
  intro t ht
  rcases List.mem_append.mp ht with h|h <;> obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  · exact (supplied (proper (source hv)).2).1
  exact (supplied (proper (source hv)).2).2

theorem stock_size (P : Pol) (B : List Span) : (stock P B).length≤B.length := by
  have h := ((no_duplicate _).subperm (inventory P B)).length_le
  simp only [events,tags,List.length_append,List.length_map,rows] at h
  exact Nat.le_of_mul_le_mul_left (by simpa only [two_mul] using h : 2*(stock P B).length ≤ 2*B.length) (by decide)

end Kasumi.Window
#print axioms Kasumi.Window.distinct
#print axioms Kasumi.Window.no_duplicate
#print axioms Kasumi.Window.paired
#print axioms Kasumi.Window.supplied
#print axioms Kasumi.Window.inventory
#print axioms Kasumi.Window.stock_size
