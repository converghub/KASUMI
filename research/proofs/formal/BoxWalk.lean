import BoxCorners

/-! Sort pressure endpoints once. Advance an affine segment by adding or removing one free pressure at a time, then solve one linear equation. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type} {D : Set α} {u f g : α → ℝ} {d h q r x y z t a b c w : ℝ}
variable {e : Span ℝ} {C : Limits ℝ} (P : Profile D u f q C)

variable {P Q : List (Span ℝ)} {I J : Span ℝ} {X Y Z : List ℝ} {m n i j : ℕ}

variable {F G : ℝ → ℝ} {s : ℝ}
variable {T : Jumps ℝ} {m₀ c₀ lo hi : ℝ} {k : ℝ × ℝ}

def root (s c m y : K) := if m=0 then y else (s-c)/m

def sweep (s : K) : Jumps K → K → K → K → K
  | [],c,m,y => root s c m y
  | e::T,c,m,y =>
    if s≤c+m*e.1 then root s c m y
    else sweep s T (c-e.2*e.1) (m+e.2) e.1

def solve (P : List (Span K)) (s : K) := sweep s (sortedEvents P) (base P) 0 (first P)
def flat (P : List (Span K)) (s : K) := rowAt P (solve P s)

def Sequence (T : Jumps ℝ) (lo hi : ℝ) :=
  lo≤hi ∧ (∀ k∈T, k.1∈Icc lo hi) ∧ T.Pairwise (fun e u => e.1≤u.1)

theorem sequence_range (hp : Regular P) :
    first P≤last P ∧ ∀ k∈events P, k.1∈Icc (first P) (last P) := by
  induction P with
  | nil => simp [first,last,events]
  | cons I P ih =>
    obtain ⟨hI,ht⟩ := strip.mp hp
    have hl := lower (List.mem_cons_self (a:=I) (l:=P))
    have hu := upper (List.mem_cons_self (a:=I) (l:=P))
    refine ⟨hl.trans (hI.trans hu),fun k hk => ?_⟩
    rw [events,List.mem_cons,List.mem_cons] at hk
    rcases hk with rfl|rfl|hk
    · exact ⟨hl,hI.trans hu⟩
    · exact ⟨hl.trans hI,hu⟩
    have h := (ih ht).2 k hk
    exact ⟨(min_le_right _ _).trans h.1,h.2.trans (le_max_right _ _)⟩

theorem ordered_events (hp : Regular P) : Sequence (sortedEvents P) (first P) (last P) := by
  have hh := sequence_range hp
  have hs := List.sorted_mergeSort (le:=ascending (K:=ℝ))
    (by simp [ascending];intros;exact le_trans ‹_› ‹_›)
    (by simp [ascending];intros;apply le_total) (events P)
  exact ⟨hh.1,fun e he => hh.2 e ((List.mergeSort_perm _ _).mem_iff.mp he),
    by simpa [ascending,sortedEvents] using hs⟩

theorem root_cross (hl : lo≤hi) (h₁ : c₀+m₀*lo≤s) (h₂ : s≤c₀+m₀*hi) :
    root s c₀ m₀ lo∈Icc lo hi ∧ c₀+m₀*root s c₀ m₀ lo=s := by
  rw [root]
  split
  · rename_i he
    rw [he,zero_mul] at h₁ h₂ ⊢
    exact ⟨⟨le_rfl,hl⟩,h₁.antisymm h₂⟩
  rename_i he
  have hm : c₀+m₀*((s-c₀)/m₀)=s := by rw [mul_div_cancel₀ _ he,add_sub_cancel]
  obtain h|h := lt_or_gt_of_ne he
  · have rev {a b : ℝ} (ha : c₀+m₀*a≤c₀+m₀*b) : b≤a := by
      apply (mul_le_mul_iff_of_pos_left (neg_pos.mpr h)).mp
      linarith only [ha]
    rw [←hm] at h₁ h₂
    exact ⟨⟨hl.trans (rev h₂),(rev h₁).trans hl⟩,hm⟩
  refine ⟨⟨(le_div_iff₀ h).mpr ?_,(div_le_iff₀ h).mpr ?_⟩,hm⟩ <;> linarith only [h₁,h₂]

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.sequence_range
#print axioms Kasumi.PressureBox.ordered_events
#print axioms Kasumi.PressureBox.root_cross
