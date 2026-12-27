import WindowPack

/-! Keep only inclusively maximal open exclusions. No endpoint is rounded
and a pair of holes meeting at one endpoint stays separate. -/
namespace Kasumi.Window
open RawRank Buried Buried.Hermite PressureScan Condition Fiber
variable {U V : List ℝ} {B : List Span} {l u : ℚ}
variable {a : Buried.Range} {o : PressureScan.Data} {A : Train a} {x y : ℝ}
variable {m n : ℕ} {I : Span}

def Covers (v w : Span) := v.1≤w.1 ∧ w.2≤v.2
instance (v w : Span) : Decidable (Covers v w) := by unfold Covers; infer_instance

theorem covers_avoids {v w : Span} (h : Covers v w) (hx : avoids x v) : avoids x w :=
  hx.imp (fun a => a.trans (Rat.cast_le.mpr h.1)) (fun b => (Rat.cast_le.mpr h.2).trans b)

def insert (w : Span) (B : List Span) :=
  if ∃ v∈B, Covers v w then B else w::B.filter fun v => ¬ Covers w v

def prune (B : List Span) := B.foldr insert []

theorem insert_correct (w : Span) (B : List Span) :
    (∀ v∈insert w B, avoids x v) ↔ avoids x w ∧ ∀ v∈B, avoids x v := by
  unfold insert
  split
  · rename_i h
    obtain ⟨v,hv,hw⟩ := h
    exact ⟨fun hs => ⟨covers_avoids hw (hs v hv),hs⟩, And.right⟩
  simp only [List.forall_mem_cons,List.mem_filter,decide_eq_true_eq]
  refine ⟨?_, fun h => ⟨h.1,fun v hv => h.2 v hv.1⟩⟩
  rintro ⟨hw,h⟩
  refine ⟨hw,fun v hv => ?_⟩
  by_cases hh : Covers w v
  · exact covers_avoids hh hw
  exact h v ⟨hv,hh⟩

theorem prune_correct (B : List Span) :
    (∀ v∈prune B, avoids x v) ↔ ∀ v∈B, avoids x v := by
  induction B with
  | nil => simp [prune]
  | cons w B ih =>
    change (∀ v∈insert w (prune B), _) ↔ _
    rw [insert_correct,ih,List.forall_mem_cons]

def Apart (v w : Span) := ¬ Covers v w ∧ ¬ Covers w v

theorem source {v : Span} (hv : v∈prune B) : v∈B := by
  induction B with
  | nil => simp [prune] at hv
  | cons w B ih =>
    change v∈insert w (prune B) at hv
    rw [List.mem_cons]
    unfold insert at hv
    split at hv
    · exact Or.inr (ih hv)
    exact (List.mem_cons.mp hv).imp_right fun h => ih (List.mem_filter.mp h).1

theorem apart (B : List Span) : (prune B).Pairwise Apart := by
  induction B with
  | nil => simp [prune]
  | cons w B ih =>
    change (insert w (prune B)).Pairwise Apart
    unfold insert
    split
    · exact ih
    rename_i h
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih.filter _⟩
    intro v hv
    obtain ⟨hm,hn⟩ := List.mem_filter.mp hv
    exact ⟨of_decide_eq_true hn,fun hc => h ⟨v,hm,hc⟩⟩

end Kasumi.Window
#print axioms Kasumi.Window.covers_avoids
#print axioms Kasumi.Window.insert_correct
#print axioms Kasumi.Window.prune_correct
#print axioms Kasumi.Window.source
#print axioms Kasumi.Window.apart
