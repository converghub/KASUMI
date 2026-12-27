import RawRankFold

/-! Read the weak order-statistic inequalities with the correct multiplicity conventions. -/
namespace Kasumi.RawRank
open Buried Buried.Hermite PressureScan Condition
variable {a : Buried.Range} {o : PressureScan.Data} {A : Train a} {x y z q : ℝ}
variable {U V : List ℝ} {m n i : ℕ} {w : ℚ}

theorem prefix_count (p : ℝ → Bool) (hp : ∀ {x y}, x≤y → p y=true → p x=true)
    (hs : U.Pairwise (·≤·)) (hi : i<U.length) :
    (U.filter p).length ≤ i ↔ ¬p U[i]=true := by
  induction U generalizing i with
  | nil => simp at hi
  | cons x U ih =>
    rw [List.pairwise_cons] at hs
    by_cases hx : p x=true
    · rw [List.filter_cons_of_pos hx,List.length_cons]
      cases i with
      | zero => simp [hx]
      | succ i =>
        rw [Nat.succ_le_succ_iff,List.getElem_cons_succ]
        exact ih hs.2 _
    have hn : ∀ z∈x::U, ¬p z=true := by
      intro z hz h
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hx h
      exact hx (hp (hs.1 z hz) h)
    rw [List.filter_eq_nil_iff.mpr hn,List.length_nil]
    exact iff_of_true (Nat.zero_le _) (hn _ (List.getElem_mem hi))

theorem split_at (U : List ℝ) (q : ℝ) :
    (U.filter fun z => decide (z≤q)).length+(U.filter fun z => decide (q<z)).length=U.length := by
  induction U with
  | nil => rfl
  | cons z U ih =>
    rcases le_or_gt z q with hz|hz
    · simp [hz,not_lt.mpr hz];omega
    simp [hz,not_le.mpr hz];omega

theorem lower_rank (hs : U.Pairwise (·≤·)) (hi : i<U.length) (w : ℚ) :
    Accept U ⟨w,false,i⟩ ↔ (w:ℝ)≤U[i] := by
  have hh := prefix_count (fun p => decide (p<(w:ℝ))) (by
    intro x y hxy hy
    exact decide_eq_true (lt_of_le_of_lt hxy (of_decide_eq_true hy))) hs hi
  simpa [Accept,positive,List.filter_map,Function.comp_def,side] using hh

theorem upper_rank (hs : U.Pairwise (·≤·)) (hi : i<U.length) (w : ℚ) :
    Accept U ⟨w,true,U.length-(i+1)⟩ ↔ U[i]≤(w:ℝ) := by
  have hh := prefix_count (fun p => decide (p≤(w:ℝ))) (by
    intro x y hxy hy
    exact decide_eq_true (hxy.trans (of_decide_eq_true hy))) hs hi
  simp only [decide_eq_true_eq] at hh
  have he := split_at U w
  simp only [Accept,positive,List.filter_map,Function.comp_def,side,if_true,sub_pos,List.length_map]
  rw [←not_iff_not,←hh]
  omega

end Kasumi.RawRank
#print axioms Kasumi.RawRank.prefix_count
#print axioms Kasumi.RawRank.split_at
#print axioms Kasumi.RawRank.lower_rank
#print axioms Kasumi.RawRank.upper_rank
