import ImpactGaugeTest

/-! A finite subdivision trace. Every retained leaf records the maximum
possible violation of the oriented velocity test. A depth, time or sample
budget may stop refinement at any such leaf. Only visited leaves need
bounds. The error of a union is a maximum, independent of tree depth. -/
noncomputable section
namespace Kasumi.Impact.Gauge
open Set

structure Cell where
  lo : ℝ
  hi : ℝ

def contains (b : Cell) (g : ℝ) := g ∈ Icc b.lo b.hi
def covers (bs : List Cell) (g : ℝ) := ∃ b ∈ bs, contains b g
def middle (b : Cell) := (b.lo+b.hi)/2
def left (b : Cell) : Cell := ⟨b.lo,middle b⟩
def right (b : Cell) : Cell := ⟨middle b,b.hi⟩
def signedBox (above : Bool) (v : Cell) := if above then v else Cell.mk (-v.hi) (-v.lo)

def Encloses (o : Shot) (t : Test) (b v : Cell) :=
  ∀ g ∈ o.allowed, contains b g → contains v (score o t g)

variable {o : Shot} {t : Test} {b v : Cell} {bs cs : List Cell} {g d : ℝ}

theorem enclose_score (hx : 0 < t.x)
    (h : ∀ g ∈ o.allowed, contains b g → contains v (margin o t.load t.x g)) :
    Encloses o t b (signedBox t.above v) := by
  intro g hg hm
  have hk := h g hg hm
  rw [score,if_neg (not_le.mpr hx),signedBox,orient]
  split
  · exact hk
  · exact ⟨neg_le_neg hk.2,neg_le_neg hk.1⟩

theorem enclose_nonpositive (o : Shot) (b : Cell) (hx : t.x ≤ 0) :
    Encloses o t b (signedBox t.above ⟨1,1⟩) := by
  intro g _ _
  simp [score,orient,signedBox,contains,hx]
  split <;> simp

theorem covers_append : covers (bs ++ cs) g ↔ covers bs g ∨ covers cs g := by
  simp [covers,List.mem_append,or_and_right,exists_or]

theorem covers_cons : covers (b :: bs) g ↔ contains b g ∨ covers bs g := by
  simp [covers,or_and_right,exists_or]

theorem covers_single : covers [b] g ↔ contains b g := by simp [covers]

theorem split_cell (b : Cell) (g : ℝ) :
    contains b g ↔ contains (left b) g ∨ contains (right b) g := by
  constructor
  · intro h
    rcases le_total g (middle b) with e|e
    · exact Or.inl ⟨h.1,e⟩
    · exact Or.inr ⟨e,h.2⟩
  · rintro (⟨h,k⟩|⟨h,k⟩)
    · change g ≤ (b.lo+b.hi)/2 at k
      change b.lo ≤ g at h
      exact ⟨h,by linarith⟩
    · change (b.lo+b.hi)/2 ≤ g at h
      change g ≤ b.hi at k
      exact ⟨by linarith,k⟩

inductive Clip (o : Shot) (t : Test) : Cell → List Cell → ℝ → Prop where
  | reject {b v} (hv : Encloses o t b v) (hn : v.hi < 0) : Clip o t b [] 0
  | keep {b v} (hv : Encloses o t b v) (hp : 0 ≤ v.hi) :
      Clip o t b [b] (max 0 (-v.lo))
  | split {b bs cs d e} (hl : Clip o t (left b) bs d) (hr : Clip o t (right b) cs e) :
      Clip o t b (bs ++ cs) (max d e)

theorem clip_cover (h : Clip o t b bs d) (hg : g ∈ o.allowed) :
    (contains b g ∧ 0 ≤ score o t g → covers bs g) ∧
    (covers bs g → contains b g ∧ -d ≤ score o t g) := by
  induction h with
  | reject hv hn =>
    constructor
    · rintro ⟨hm,hp⟩
      exact (not_le.mpr hn (hp.trans (hv g hg hm).2)).elim
    · simp [covers]
  | keep hv _ =>
    rw [covers_single]
    refine ⟨And.left,fun hm => ⟨hm,?_⟩⟩
    exact (neg_le.mpr (le_max_right _ _)).trans (hv g hg hm).1
  | @split b bs cs d e _ _ hl hr =>
    rw [split_cell,covers_append]
    constructor
    · rintro ⟨h|h,hp⟩
      · exact Or.inl (hl.1 ⟨h,hp⟩)
      · exact Or.inr (hr.1 ⟨h,hp⟩)
    · rintro (h|h)
      · exact ⟨Or.inl (hl.2 h).1,(neg_le_neg (le_max_left d e)).trans (hl.2 h).2⟩
      · exact ⟨Or.inr (hr.2 h).1,(neg_le_neg (le_max_right d e)).trans (hr.2 h).2⟩

theorem clip_error_nonnegative (h : Clip o t b bs d) : 0 ≤ d := by
  induction h with
  | reject => exact le_rfl
  | keep => exact le_max_left _ _
  | split _ _ hl _ => exact hl.trans (le_max_left _ _)

theorem retained_error (hv : Encloses o t b v) (hp : 0 ≤ v.hi) (hg : g ∈ o.allowed)
    (hm : contains b g) :
    max 0 (-score o t g) ≤ max 0 (-v.lo) ∧ max 0 (-v.lo) ≤ v.hi-v.lo := by
  have h := hv g hg hm
  exact ⟨max_le_max le_rfl (neg_le_neg h.1),
    max_le (sub_nonneg.mpr (h.1.trans h.2)) (by linarith only [hp])⟩

end Kasumi.Impact.Gauge
#print axioms Kasumi.Impact.Gauge.enclose_score
#print axioms Kasumi.Impact.Gauge.enclose_nonpositive
#print axioms Kasumi.Impact.Gauge.covers_append
#print axioms Kasumi.Impact.Gauge.covers_cons
#print axioms Kasumi.Impact.Gauge.covers_single
#print axioms Kasumi.Impact.Gauge.split_cell
#print axioms Kasumi.Impact.Gauge.clip_cover
#print axioms Kasumi.Impact.Gauge.clip_error_nonnegative
#print axioms Kasumi.Impact.Gauge.retained_error
