import RawRankSigns

/-! Two sign counts together use at most the polynomial degree. Adjacent zeros and all multiplicities are allowed. -/
namespace Kasumi.RawRank
variable {s t x y z q : ℝ} {A B : List ℝ} {n k : ℕ}

def flip (A : List ℝ) := A.map Neg.neg

def stripe : List ℝ → List ℝ
  | [] => []
  | x::A => x::flip (stripe A)

theorem flip_change (s : ℝ) (A : List ℝ) :
    changes s (flip A)=changes (-s) A := by
  induction A generalizing s with
  | nil => rfl
  | cons x A ih =>
    rw [show flip (x::A)= -x::flip A from rfl,changes,changes,ih,ih,neg_neg]
    simp [jump,and_comm,or_comm]

theorem twin (s t x : ℝ) :
    jump s x+jump t x ≤ 1+(if t= -s then 0 else 1) := by
  split
  · subst t
    rcases lt_trichotomy s 0 with h|h|h
    · simp [jump,h,not_lt.mpr h.le]
      split_ifs <;> first | omega | linarith
    · simp [h,jump]
    simp [jump,h,not_lt.mpr h.le]
    split_ifs <;> first | omega | linarith
  exact Nat.add_le_add (price ..) (price ..)

theorem capacity (s t : ℝ) (A : List ℝ) :
    changes s A+changes t (stripe A) ≤ A.length+(if t= -s then 0 else 1) := by
  induction A generalizing s t with
  | nil => simp [changes,stripe]
  | cons x A ih =>
    rw [stripe,List.length_cons]
    by_cases hx : x=0
    · rw [hx,skip,skip,flip_change]
      have h := ih s (-t)
      split_ifs at * <;> omega
    rw [take _ hx,take _ hx,flip_change]
    have h := ih x (-x)
    rw [if_pos rfl] at h
    have hp := twin s t x
    omega

theorem bounded (h : A≠[]) :
    changes 0 A+changes 0 (stripe A) ≤ A.length-1 := by
  obtain ⟨x,B,rfl⟩ := List.exists_cons_of_ne_nil h
  rw [first,stripe,first,flip_change,List.length_cons,Nat.add_sub_cancel]
  simpa using capacity x (-x) B

end Kasumi.RawRank
#print axioms Kasumi.RawRank.flip_change
#print axioms Kasumi.RawRank.twin
#print axioms Kasumi.RawRank.capacity
#print axioms Kasumi.RawRank.bounded
