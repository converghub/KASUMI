import ImpactGaugeRestrict

/-! A retained physical exponent can lie just outside the unrounded
algebraic hull. Projection to that hull is still physical. Nonconstant
algebraic constraints come exclusively from stiffer receivers. -/
noncomputable section
namespace Kasumi.Impact.Gauge
open Echo Set

def kind (o : Shot) (t : Test) : Rule → Prop
  | .bound _ _ => o.Z < t.load.Z o.d
  | .defer u => u = t
  | _ => True

variable {o : Shot} {t : Test} {tests : List Test} {available : Test → Bool}
variable {w : Hull} {g : ℝ}

theorem rule_kind (o : Shot) (available : Test → Bool) (t : Test) :
    kind o t (decideRule o available t) := by
  have h : kind o t (greater t.above) := by cases t.above <;> trivial
  have k : kind o t (smaller t.above) := by cases t.above <;> trivial
  rw [decideRule]
  split
  next =>
    unfold classify
    dsimp only
    split
    · exact h
    split
    · split
      · exact h
      · trivial
    split
    · split
      · exact k
      · trivial
    next he =>
      split
      next hx =>
        have hs : o.Z < t.load.Z o.d := by
          rw [←sq_lt_sq₀ o.Z_pos.le (t.load.Z_pos o.rise.le).le,t.load.Z_sq o.rise.le]
          exact lt_of_not_ge (fun f => he ⟨hx.le,f⟩)
        rw [compressionRule]
        split
        · exact h
        split
        · exact k
        split
        · trivial
        · exact hs
      next => rfl
  next => rfl

theorem inside_step {k : Rule} (hk : kind o t k) (hi : inside (intersectRule o w k) g) :
    inside w g ∧ (∀ u ∈ w.pending, u ∈ (intersectRule o w k).pending) ∧
      (t ∈ (intersectRule o w k).pending ∨ k = .pass ∨
        (o.Z < t.load.Z o.d ∧ accepts o g k)) := by
  cases k with
  | pass => exact ⟨hi,fun _ h => h,Or.inr (Or.inl rfl)⟩
  | reject =>
    simp only [inside,intersectRule,mem_Icc,rational_value] at hi
    exact (not_le.mpr o.G_gt (hi.1.trans hi.2)).elim
  | defer u =>
    have he : u = t := hk
    subst u
    exact ⟨hi,fun _ h => List.mem_cons_of_mem _ h,Or.inl (List.mem_cons_self ..)⟩
  | bound b c =>
    cases b
    · simp only [inside,intersectRule,smaller_value,mem_Icc,le_min_iff] at hi
      exact ⟨⟨hi.1,hi.2.1⟩,fun _ h => h,Or.inr (Or.inr ⟨hk,hi.2.2⟩)⟩
    · simp only [inside,intersectRule,larger_value,mem_Icc,max_le_iff] at hi
      exact ⟨⟨hi.1.1,hi.2⟩,fun _ h => h,Or.inr (Or.inr ⟨hk,hi.1.2⟩)⟩

theorem reduce_partition (hi : inside (reduceTests o available tests) g) (ht : t ∈ tests) :
    t ∈ (reduceTests o available tests).pending ∨
    decideRule o available t = .pass ∨
    (o.Z < t.load.Z o.d ∧ accepts o g (decideRule o available t)) := by
  induction tests with
  | nil => simp at ht
  | cons u us ih =>
    rw [reduceTests] at hi ⊢
    obtain ⟨hm,he,hk⟩ := inside_step (rule_kind o available u) hi
    rcases List.mem_cons.mp ht with rfl|ht
    · exact hk
    · exact (ih hm ht).imp_left (he t)

def rounding (w : Hull) (g : ℝ) := max 0 (max (value w.lo - g) (g - value w.hi))

theorem rounding_nonnegative (w : Hull) (g : ℝ) : 0 ≤ rounding w g := le_max_left _ _

theorem rounding_error {l r ε : ℝ} (hg : g ∈ Icc l r)
    (hl : value w.lo - l ≤ ε) (hr : r - value w.hi ≤ ε) (he : 0 ≤ ε) :
    rounding w g ≤ ε :=
  max_le he (max_le ((sub_le_sub_left hg.1 _).trans hl) ((sub_le_sub_right hg.2 _).trans hr))

theorem project (hg : g ∈ o.allowed) (h : ∃ y ∈ o.allowed, inside w y) :
    ∃ z ∈ o.allowed, inside w z ∧ |g-z| ≤ rounding w g := by
  obtain ⟨y,hy,hm⟩ := h
  rcases le_or_gt (value w.lo) g with hl|hl
  · rcases le_or_gt g (value w.hi) with hr|hr
    · exact ⟨g,hg,⟨hl,hr⟩,by simpa using rounding_nonnegative w g⟩
    · refine ⟨value w.hi,allowed_between hy hg ⟨hm.2,hr.le⟩,⟨hm.1.trans hm.2,le_rfl⟩,?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hr.le)]
      exact (le_max_right _ _).trans (le_max_right _ _)
  · refine ⟨value w.lo,allowed_between hg hy ⟨hl.le,hm.1⟩,⟨le_rfl,hm.1.trans hm.2⟩,?_⟩
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hl.le)]
    exact (le_max_left _ _).trans (le_max_right _ _)

end Kasumi.Impact.Gauge
#print axioms Kasumi.Impact.Gauge.rule_kind
#print axioms Kasumi.Impact.Gauge.inside_step
#print axioms Kasumi.Impact.Gauge.reduce_partition
#print axioms Kasumi.Impact.Gauge.rounding_nonnegative
#print axioms Kasumi.Impact.Gauge.rounding_error
#print axioms Kasumi.Impact.Gauge.project
