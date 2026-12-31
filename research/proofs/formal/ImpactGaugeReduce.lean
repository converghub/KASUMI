import ImpactGaugeRule

/-! Simultaneous algebraic reduction for any finite list of levels. The
comparison of two cuts precedes the optional passage to outer intervals.
In particular two touching cuts are feasible exactly when their shared
point is a physical exponent and all deferred tests hold there. -/
noncomputable section
namespace Kasumi.Impact.Gauge
open Set

def largerCut (s t : Cut) := if compareKey s t ≤ 0 then t else s
def smallerCut (s t : Cut) := if compareKey s t ≤ 0 then s else t

theorem larger_value (s t : Cut) : value (largerCut s t) = max (value s) (value t) := by
  simp only [largerCut,←cut_le]
  split
  next h => exact (max_eq_right h).symm
  next h => exact (max_eq_left (le_of_not_ge h)).symm

theorem smaller_value (s t : Cut) : value (smallerCut s t) = min (value s) (value t) := by
  simp only [smallerCut,←cut_le]
  split
  next h => exact (min_eq_left h).symm
  next h => exact (min_eq_right (le_of_not_ge h)).symm

structure Hull where
  lo : Cut
  hi : Cut
  pending : List Test

def initial (o : Shot) : Hull := ⟨rational 1,rational o.G,[]⟩

def intersectRule (o : Shot) (w : Hull) : Rule → Hull
  | .pass => w
  | .reject => ⟨rational o.G,rational 1,[]⟩
  | .bound true c => {w with lo := largerCut w.lo c}
  | .bound false c => {w with hi := smallerCut w.hi c}
  | .defer t => {w with pending := t :: w.pending}

def reduceTests (o : Shot) (available : Test → Bool) : List Test → Hull
  | [] => initial o
  | t :: ts => intersectRule o (reduceTests o available ts) (decideRule o available t)

def inside (w : Hull) (g : ℝ) := g ∈ Icc (value w.lo) (value w.hi)

def surviving (o : Shot) (w : Hull) (g : ℝ) :=
  inside w g ∧ ∀ t ∈ w.pending, 0 ≤ score o t g

def live (o : Shot) (w : Hull) :=
  compareKey w.lo w.hi ≤ 0 ∧ compareKey (rational 1) w.hi < 0 ∧
    (0 < o.p ∨ compareKey w.lo (rational o.G) < 0)

variable {o : Shot} {w : Hull} {tests : List Test} {g l r : ℝ} {available : Test → Bool}

theorem intersect_iff (o : Shot) (w : Hull) (g : ℝ) (k : Rule) :
    surviving o (intersectRule o w k) g ↔ accepts o g k ∧ surviving o w g := by
  cases k with
  | pass => simp [surviving,intersectRule,accepts]
  | reject =>
    simp only [surviving,inside,intersectRule,rational_value,mem_Icc,accepts,false_and]
    exact iff_false_intro (fun h => not_le.mpr o.G_gt (h.1.1.trans h.1.2))
  | bound b c =>
    cases b <;> simp [surviving,inside,intersectRule,accepts,larger_value,smaller_value,
      and_left_comm,and_comm,and_assoc]
  | defer t =>
    simp [surviving,inside,intersectRule,accepts,and_left_comm,and_comm,and_assoc]

theorem reduce_bounded (o : Shot) (available : Test → Bool) (tests : List Test) :
    let w := reduceTests o available tests
    1 ≤ value w.lo ∧ value w.hi ≤ o.G := by
  induction tests with
  | nil => simp [reduceTests,initial,rational_value]
  | cons t ts ih =>
    dsimp only at ih ⊢
    rw [reduceTests]
    cases decideRule o available t with
    | pass => exact ih
    | reject => simp [intersectRule,rational_value,o.G_gt.le]
    | bound b c =>
      cases b
      · exact ⟨ih.1,by simp only [intersectRule,smaller_value]; exact (min_le_left _ _).trans ih.2⟩
      · exact ⟨by simp only [intersectRule,larger_value]; exact ih.1.trans (le_max_left _ _),ih.2⟩
    | defer _ => exact ih

theorem reduce_tests (o : Shot) (available : Test → Bool) (tests : List Test) (g : ℝ) :
    compatible o tests g ↔ g ∈ o.allowed ∧ surviving o (reduceTests o available tests) g := by
  unfold compatible
  refine and_congr_right fun hg => ?_
  induction tests with
  | nil =>
    have hm := allowed_closed hg
    simp [reduceTests,surviving,initial,inside,rational_value,hm]
  | cons t ts ih =>
    rw [reduceTests,intersect_iff,decide_rule o available t hg,←ih,List.forall_mem_cons]

theorem physical_interval (hl : 1 ≤ l) (hr : r ≤ o.G) :
    (∃ g ∈ o.allowed, g ∈ Icc l r) ↔ l ≤ r ∧ 1 < r ∧ (0 < o.p ∨ l < o.G) := by
  constructor
  · rintro ⟨g,hg,⟨h₁,h₂⟩⟩
    refine ⟨h₁.trans h₂,hg.1.trans_le h₂,?_⟩
    rcases o.pressure.eq_or_lt with hp|hp
    · exact Or.inr (h₁.trans_lt (hg.2.2 hp.symm))
    · exact Or.inl hp
  · rintro ⟨h,h₁,h₂⟩
    rcases h.eq_or_lt with he|he
    · refine ⟨r,⟨h₁,hr,fun hp => ?_⟩,h,le_rfl⟩
      rw [←he]
      exact h₂.resolve_left (by rw [hp]; exact lt_irrefl _)
    · obtain ⟨z,hz,hw⟩ := exists_between he
      exact ⟨z,o.open_allowed ⟨hl.trans_lt hz,hw.trans_le hr⟩,hz.le,hw.le⟩

theorem live_iff (o : Shot) (available : Test → Bool) (tests : List Test) :
    let w := reduceTests o available tests
    live o w ↔ ∃ g ∈ o.allowed, inside w g := by
  intro w
  obtain ⟨hl,hr⟩ := reduce_bounded o available tests
  rw [live,←cut_le,←cut_lt,←cut_lt,rational_value,rational_value]
  exact (physical_interval hl hr).symm

theorem algebraic_iff (hp : (reduceTests o available tests).pending = []) :
    (∃ g, compatible o tests g) ↔ live o (reduceTests o available tests) := by
  have he := live_iff o available tests
  dsimp only at he
  rw [he]
  apply exists_congr
  intro g
  simp [reduce_tests o available tests g,surviving,hp]

theorem impossible (hw : ¬live o (reduceTests o available tests)) :
    ¬∃ g, compatible o tests g := by
  rintro ⟨g,hg⟩
  obtain ⟨h,k⟩ := (reduce_tests o available tests g).mp hg
  exact hw ((live_iff o available tests).mpr ⟨g,h,k.1⟩)

theorem touching (he : compareKey (reduceTests o available tests).lo
    (reduceTests o available tests).hi = 0) :
    let w := reduceTests o available tests
    compatible o tests g ↔
      g = value w.lo ∧ g ∈ o.allowed ∧ ∀ t ∈ w.pending, 0 ≤ score o t g := by
  intro w
  have h : value w.lo = value w.hi := (cut_eq _ _).mpr he
  rw [reduce_tests o available tests g,surviving,inside,←h,Icc_self,mem_singleton_iff]
  exact and_left_comm

theorem hull_enclosure (hg : compatible o tests g)
    (hl : l ≤ value (reduceTests o available tests).lo)
    (hr : value (reduceTests o available tests).hi ≤ r) :
    g ∈ Icc l r := by
  have hm := ((reduce_tests o available tests g).mp hg).2.1
  exact ⟨hl.trans hm.1,hm.2.trans hr⟩

end Kasumi.Impact.Gauge
#print axioms Kasumi.Impact.Gauge.larger_value
#print axioms Kasumi.Impact.Gauge.smaller_value
#print axioms Kasumi.Impact.Gauge.intersect_iff
#print axioms Kasumi.Impact.Gauge.reduce_bounded
#print axioms Kasumi.Impact.Gauge.reduce_tests
#print axioms Kasumi.Impact.Gauge.physical_interval
#print axioms Kasumi.Impact.Gauge.live_iff
#print axioms Kasumi.Impact.Gauge.algebraic_iff
#print axioms Kasumi.Impact.Gauge.impossible
#print axioms Kasumi.Impact.Gauge.touching
#print axioms Kasumi.Impact.Gauge.hull_enclosure
