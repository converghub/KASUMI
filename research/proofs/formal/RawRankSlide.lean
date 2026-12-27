import RawRankSigns

/-! Multiplying by a positive-root factor raises the variation by at least one. The coefficients are stored in ascending order. -/
namespace Kasumi.RawRank
variable {s t x y z q : ℝ} {A B : List ℝ} {n k : ℕ}

def slide (q x : ℝ) : List ℝ → List ℝ
  | [] => [x]
  | y::A => (x-q*y)::slide q y A

def bump (q : ℝ) : List ℝ → List ℝ
  | [] => []
  | x::A => (-q*x)::slide q x A

theorem local_step (hq : 0<q) (s x y : ℝ) (A : List ℝ) :
    changes s (x::y::A) ≤ changes s ((x-q*y)::y::A) := by
  by_cases hx : x=0
  · rw [hx,skip]; exact insert ..
  rcases lt_or_gt_of_ne hx with hx|hx
  · by_cases hy : y<0
    · rw [same (Or.inl ⟨hx,hy⟩) s]
      have he : changes s (y::y::A)=changes s (y::A) := by simp [changes,jump,hy,hy.ne,hy.le]
      rw [he]
      exact insert ..
    exact (same (Or.inl ⟨hx,sub_neg.mpr (hx.trans_le (mul_nonneg hq.le (not_lt.mp hy)))⟩)
      s (y::A)).le
  by_cases hy : 0<y
  · rw [same (Or.inr ⟨hx,hy⟩) s]
    have he : changes s (y::y::A)=changes s (y::A) := by simp [changes,jump,hy,hy.ne',hy.le]
    rw [he]
    exact insert ..
  have ha : 0<x-q*y := sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos hq.le (not_lt.mp hy)).trans_lt hx)
  exact (same (Or.inr ⟨hx,ha⟩) s (y::A)).le

theorem preserved (hq : 0<q) (s x : ℝ) (A : List ℝ) :
    changes s (x::A)≤changes s (slide q x A) := by
  induction A generalizing s x with
  | nil => exact le_rfl
  | cons y A ih =>
    refine (local_step hq s x y A).trans ?_
    rw [slide]
    by_cases he : x-q*y=0
    · rw [he,skip,skip]; exact ih _ _
    rw [take _ he,take _ he]
    exact Nat.add_le_add_left (ih _ _) _

theorem gain (hq : 0<q) (h : ∃ x∈A, x≠0) :
    changes 0 A+1≤changes 0 (bump q A) := by
  induction A with
  | nil => simp at h
  | cons x A ih =>
    by_cases hx : x=0
    · subst x
      rw [skip,bump,neg_mul,mul_zero,neg_zero,skip]
      cases A with
      | nil => simp at h
      | cons y B =>
        simp only [List.mem_cons] at h
        obtain ⟨z,hz,ha⟩ := h
        rw [slide,zero_sub,←neg_mul]
        exact ih ⟨z,List.mem_cons.mpr (hz.resolve_left ha),ha⟩
    have hp : jump (-q*x) x=1 := by
      rw [jump,if_pos]
      rcases lt_or_gt_of_ne hx with hx|hx
      · exact Or.inr ⟨hx,mul_pos_of_neg_of_neg (neg_neg_of_pos hq) hx⟩
      exact Or.inl ⟨mul_neg_of_neg_of_pos (neg_neg_of_pos hq) hx,hx⟩
    rw [bump,first,first]
    exact le_trans (by rw [take _ hx,hp,Nat.add_comm]) (preserved hq (-q*x) x A)

end Kasumi.RawRank
#print axioms Kasumi.RawRank.local_step
#print axioms Kasumi.RawRank.preserved
#print axioms Kasumi.RawRank.gain
