import ConditionBands

/-! A violated constraint always provides a sound direction, and a zero decision proves simultaneous feasibility. -/
namespace Kasumi.Condition
open Cut Fiber

variable {n : ℕ} {L : System n} {S : List Band} {x y z : ℝ} {I : Box ℚ} {k : ℕ}

theorem insert (b : Band) : Allow L (b::S) x ↔ Holds b x ∧ Allow L S x := by
  simp only [Allow,List.forall_mem_cons]
  exact and_left_comm

theorem signs (hw : RightWay L S) (hx : Fits L x) :
    Statement (Allow L S) x (scanR x S) := by
  induction S with
  | nil => exact ⟨hx,by simp⟩
  | cons b S ih =>
    have hem := hw b List.mem_cons_self
    have hs : RightWay L S := fun i hi => hw i (List.mem_cons_of_mem _ hi)
    rw [scanR]
    split
    · rename_i h
      intro y hy
      have he := ((insert b).mp hy).1.2
      exact lt_of_not_ge fun ht => (not_le.mpr h) ((hem hy.1 hx ht).trans he)
    rename_i h
    split
    · rename_i g
      intro y hy
      have he := ((insert b).mp hy).1.1
      exact lt_of_not_ge fun ht => (not_le.mpr g) (he.trans (hem hx hy.1 ht))
    rename_i g
    have ha : Holds b x := ⟨le_of_not_gt g,le_of_not_gt h⟩
    specialize ih hs
    cases he : scanR x S <;> rw [he] at ih
    · exact fun y hy => ih y ((insert b).mp hy).2
    · exact (insert b).mpr ⟨ha,ih⟩
    · exact fun y hy => ih y ((insert b).mp hy).2

theorem directs (hw : RightWay L S) (x : ℝ) :
    Statement (Allow L S) x (routeR L S x) := by
  have he := group_exact x (L.map lr)
  rw [routeR]
  cases hd : group (L.map lr) x <;> rw [hd] at he
  · exact fun y hy => he y hy.1
  · exact signs hw he
  exact fun y hy => he y hy.1

theorem equal_iff (hw : RightWay L S) (c : ℚ) : route L S c=.eq ↔ Allow L S c := by
  have hh := directs hw (c:ℝ)
  rw [route_cast] at hh
  cases he : route L S c <;> rw [he] at hh
  · exact iff_of_false (by decide) (fun h => (lt_irrefl _ (hh _ h)).elim)
  · exact iff_of_true rfl hh
  exact iff_of_false (by decide) (fun h => (lt_irrefl _ (hh _ h)).elim)

theorem convexity (hw : RightWay L S) (hx : Allow L S x) (hy : Allow L S y)
    (hz : z ∈ Set.Icc x y) : Allow L S z := by
  have hd := directs hw z
  cases he : routeR L S z <;> rw [he] at hd
  · exact (not_lt.mpr hz.1 (hd x hx)).elim
  · exact hd
  exact (not_lt.mpr hz.2 (hd y hy)).elim

end Kasumi.Condition
#print axioms Kasumi.Condition.insert
#print axioms Kasumi.Condition.signs
#print axioms Kasumi.Condition.directs
#print axioms Kasumi.Condition.equal_iff
#print axioms Kasumi.Condition.convexity
