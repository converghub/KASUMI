import ImpactGaugeCell

/-! Ordered merging and repeated clipping. The forward inclusion is exact
for every finite trace. The reverse inclusion charges only the largest
remaining leaf deficit, even if many tests used the same cells. -/
noncomputable section
namespace Kasumi.Impact.Gauge
open Set

variable {o : Shot} {t : Test} {tests : List Test} {b c : Cell} {bs cs : List Cell} {g d : ℝ}

/-- Accumulate in reverse order. The lower-endpoint guard is automatic on
sorted inputs and preserves both cells if an unordered pair is supplied. -/
def insertCell (acc : List Cell) (b : Cell) : List Cell :=
  match acc with
  | [] => [b]
  | c :: cs =>
    if c.lo ≤ b.lo ∧ b.lo ≤ c.hi then ⟨c.lo,max c.hi b.hi⟩ :: cs else b :: acc

def merge (bs : List Cell) := (bs.foldl insertCell []).reverse

theorem join_cells (h : c.lo ≤ b.lo ∧ b.lo ≤ c.hi) :
    contains ⟨c.lo,max c.hi b.hi⟩ g ↔ contains c g ∨ contains b g := by
  constructor
  · rintro ⟨hl,hr⟩
    rcases le_or_gt g c.hi with he|he
    · exact Or.inl ⟨hl,he⟩
    · exact Or.inr ⟨h.2.trans he.le,(le_max_iff.mp hr).resolve_left (not_le.mpr he)⟩
  · rintro (h'|h')
    · exact ⟨h'.1,h'.2.trans (le_max_left _ _)⟩
    · exact ⟨h.1.trans h'.1,h'.2.trans (le_max_right _ _)⟩

theorem insert_cover (bs : List Cell) (b : Cell) (g : ℝ) :
    covers (insertCell bs b) g ↔ covers bs g ∨ contains b g := by
  cases bs with
  | nil => simp [insertCell,covers]
  | cons c cs =>
    rw [insertCell]
    split
    next h => simp only [covers_cons,join_cells h,or_left_comm,or_comm,or_assoc]
    next => rw [covers_cons,or_comm]

theorem accumulate_cover (bs cs : List Cell) (g : ℝ) :
    covers (bs.foldl insertCell cs) g ↔ covers cs g ∨ covers bs g := by
  induction bs generalizing cs with
  | nil => simp [covers]
  | cons b bs ih => rw [List.foldl_cons,ih,insert_cover,covers_cons,or_assoc]

theorem merge_cover (bs : List Cell) (g : ℝ) : covers (merge bs) g ↔ covers bs g := by
  have h (cs : List Cell) : covers cs.reverse g ↔ covers cs g := by simp [covers]
  rw [merge,h,accumulate_cover]
  simp [covers]

inductive Pass (o : Shot) (t : Test) : List Cell → List Cell → ℝ → Prop where
  | nil : Pass o t [] [] 0
  | cons {b bs c cs d e} (head : Clip o t b c d) (tail : Pass o t bs cs e) :
      Pass o t (b :: bs) (c ++ cs) (max d e)

theorem pass_cover (h : Pass o t bs cs d) (hg : g ∈ o.allowed) :
    (covers bs g ∧ 0 ≤ score o t g → covers cs g) ∧
    (covers cs g → covers bs g ∧ -d ≤ score o t g) := by
  induction h with
  | nil => simp [covers]
  | @cons b bs c cs d e hc _ ih =>
    have hk := clip_cover hc hg
    rw [covers_cons,covers_append]
    constructor
    · rintro ⟨h|h,hp⟩
      · exact Or.inl (hk.1 ⟨h,hp⟩)
      · exact Or.inr (ih.1 ⟨h,hp⟩)
    · rintro (h|h)
      · exact ⟨Or.inl (hk.2 h).1,(neg_le_neg (le_max_left d e)).trans (hk.2 h).2⟩
      · exact ⟨Or.inr (ih.2 h).1,(neg_le_neg (le_max_right d e)).trans (ih.2 h).2⟩

inductive Refine (o : Shot) : List Test → List Cell → List Cell → ℝ → Prop where
  | done {bs} : Refine o [] bs bs 0
  | step {t tests bs cs raw d e} (first : Pass o t bs raw d)
      (rest : Refine o tests (merge raw) cs e) :
      Refine o (t :: tests) bs cs (max d e)

theorem refine_cover (h : Refine o tests bs cs d) (hg : g ∈ o.allowed) :
    (covers bs g ∧ (∀ t ∈ tests, 0 ≤ score o t g) → covers cs g) ∧
    (covers cs g → covers bs g ∧ ∀ t ∈ tests, -d ≤ score o t g) := by
  induction h with
  | done => simp
  | @step t tests bs cs raw d e ht _ ih =>
    have hp := pass_cover ht hg
    rw [List.forall_mem_cons,List.forall_mem_cons]
    constructor
    · rintro ⟨hm,h₁,h₂⟩
      exact ih.1 ⟨(merge_cover raw g).mpr (hp.1 ⟨hm,h₁⟩),h₂⟩
    · intro hm
      obtain ⟨ha,hb⟩ := ih.2 hm
      obtain ⟨hc,hd⟩ := hp.2 ((merge_cover raw g).mp ha)
      exact ⟨hc,(neg_le_neg (le_max_left d e)).trans hd,
        fun u hu => (neg_le_neg (le_max_right d e)).trans (hb u hu)⟩

theorem refine_nonnegative (h : Refine o tests bs cs d) : 0 ≤ d := by
  induction h with
  | done => exact le_rfl
  | step _ _ ih => exact ih.trans (le_max_right _ _)

end Kasumi.Impact.Gauge
#print axioms Kasumi.Impact.Gauge.join_cells
#print axioms Kasumi.Impact.Gauge.insert_cover
#print axioms Kasumi.Impact.Gauge.accumulate_cover
#print axioms Kasumi.Impact.Gauge.merge_cover
#print axioms Kasumi.Impact.Gauge.pass_cover
#print axioms Kasumi.Impact.Gauge.refine_cover
#print axioms Kasumi.Impact.Gauge.refine_nonnegative
