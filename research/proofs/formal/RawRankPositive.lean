import RawRankFactor
import RawRankUpper

/-! The two lower bounds count all nonzero roots, with multiplicity. -/
namespace Kasumi.RawRank
variable {s t x y z q : ℝ} {A B : List ℝ} {n k : ℕ}

noncomputable def positive (A : List ℝ) : ℕ := (A.filter fun x => decide (0<x)).length

theorem count_perm (hp : A.Perm B) : positive A=positive B :=
  (hp.filter (fun x => decide (0<x))).length_eq

theorem pos_le (n : ℕ) (A : List ℝ) (h : A.length≤n) :
    positive A≤changes 0 (sequence A) := by
  induction n generalizing A with
  | zero =>
    have he : A=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simp [he,positive]
  | succ n ih =>
    by_cases hx : ∃ x∈A, 0<x
    · obtain ⟨x,hm,hx⟩ := hx
      obtain ⟨B,C,rfl⟩ := List.mem_iff_append.mp hm
      have hp : (B++x::C).Perm (x::(B++C)) := List.perm_middle
      rw [count_perm hp,perm hp]
      have hh := hp.length_eq
      rw [List.length_cons] at hh
      have ht := ih (B++C) (by omega)
      exact le_trans (by simpa [positive,hx] using ht) (add_positive hx (B++C))
    · rw [positive,List.filter_eq_nil_iff.mpr (by simpa using hx),List.length_nil]
      exact Nat.zero_le _

theorem both (A : List ℝ) (h : 0∉A) : positive A+positive (flip A)=A.length := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    rw [List.mem_cons,not_or] at h
    specialize ih h.2
    rw [show flip (x::A)= -x::flip A from rfl,List.length_cons]
    rcases lt_or_gt_of_ne h.1 with hx | hx
    · simp [positive,hx,not_lt.mpr hx.le] at ih ⊢
      omega
    · simp [positive,hx,not_lt.mpr hx.le] at ih ⊢
      omega

theorem exact_bound (n : ℕ) (A : List ℝ) (h : A.length≤n) :
    changes 0 (sequence A)=positive A := by
  induction n generalizing A with
  | zero =>
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)]
    exact Nat.eq_zero_of_le_zero (le_trans (Nat.le_add_right _ _) (total []))
  | succ n ih =>
    by_cases hx : 0∈A
    · obtain ⟨B,C,rfl⟩ := List.mem_iff_append.mp hx
      have hp : (B++0::C).Perm ((0:ℝ)::(B++C)) := List.perm_middle
      have hh := hp.length_eq
      rw [List.length_cons] at hh
      rw [count_perm hp,perm hp,strip_zero,ih _ (by omega)]
      simp [positive]
    have h₁ := both A hx
    have h₂ := total A
    have h₃ := pos_le _ _ h
    have h₄ := pos_le _ (flip A) le_rfl
    omega

theorem count (A : List ℝ) : changes 0 (sequence A)=positive A :=
  exact_bound _ _ le_rfl

end Kasumi.RawRank
#print axioms Kasumi.RawRank.count_perm
#print axioms Kasumi.RawRank.pos_le
#print axioms Kasumi.RawRank.both
#print axioms Kasumi.RawRank.exact_bound
#print axioms Kasumi.RawRank.count
