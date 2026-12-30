import ImpactGaugeReduce

/-! Verify the exact endpoint guard. An upper threshold reached at one
rejects every physical material. Equality at the right endpoint is retained
precisely at positive base pressure. -/
noncomputable section
namespace Kasumi.Impact.Gauge
open Echo Set

def upperAdmissible : Rule → Prop
  | .bound false c => 1 < value c
  | _ => True

theorem compression_upper (o : Shot) (t : Test) (hx : o.d < t.x) :
    upperAdmissible (compressionRule o t hx) := by
  rw [compressionRule]
  split
  · cases t.above <;> trivial
  next h₁ =>
    split
    · cases t.above <;> trivial
    next h₂ =>
      split
      · trivial
      · cases t.above
        · exact (active_cut hx (lt_of_not_ge h₁) (le_of_not_gt h₂)).1
        · trivial

theorem rule_upper (o : Shot) (available : Test → Bool) (t : Test) :
    upperAdmissible (decideRule o available t) := by
  rw [decideRule]
  split
  next =>
    have h : upperAdmissible (greater t.above) := by cases t.above <;> trivial
    have k : upperAdmissible (smaller t.above) := by cases t.above <;> trivial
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
    split
    next e => exact compression_upper o t e
    next => trivial
  next => trivial

theorem ordered_upper (o : Shot) (available : Test → Bool) (tests : List Test) :
    let w := reduceTests o available tests
    value w.lo ≤ value w.hi → 1 < value w.hi := by
  induction tests with
  | nil => simp [reduceTests,initial,rational_value,o.G_gt]
  | cons t ts ih =>
    dsimp only at ih ⊢
    rw [reduceTests]
    have hk := rule_upper o available t
    cases he : decideRule o available t with
    | reject =>
      simp only [intersectRule,rational_value]
      exact fun h => (not_le.mpr o.G_gt h).elim
    | pass => exact ih
    | defer _ => exact ih
    | bound b c =>
      rw [he] at hk
      cases b
      · simp only [intersectRule,smaller_value]
        intro h
        exact lt_min (ih (h.trans (min_le_left _ _))) hk
      · simp only [intersectRule,larger_value]
        exact fun h => ih ((le_max_left _ _).trans h)

theorem guard_iff (o : Shot) (available : Test → Bool) (tests : List Test) :
    let w := reduceTests o available tests
    live o w ↔ compareKey w.lo w.hi ≤ 0 ∧
      (o.p = 0 → compareKey w.lo (rational o.G) < 0) := by
  intro w
  constructor
  · rintro ⟨h,_,k⟩
    exact ⟨h,fun hp => k.resolve_left (by rw [hp]; exact lt_irrefl _)⟩
  · rintro ⟨h,k⟩
    have ht : 1 < value w.hi := ordered_upper o available tests ((cut_le _ _).mpr h)
    refine ⟨h,?_,?_⟩
    · rw [←cut_lt,rational_value]
      exact ht
    · rcases o.pressure.eq_or_lt with hp|hp
      · exact Or.inr (k hp.symm)
      · exact Or.inl hp

theorem endpoint_one {o : Shot} {L : Load} {x : ℝ} (hx : o.d < x)
    (he : key o L x 1 = 0) {a : Fluid} (ha : Fits o a) :
    x < (incident o a).star L :=
  (compression_endpoints (t := ⟨L,x,true⟩) ha hx).1 he.ge

theorem endpoint_cap {o : Shot} {L : Load} {x : ℝ} (hx : o.d < x)
    (he : key o L x o.G = 0) :
    (∃ a, Fits o a ∧ x ≤ (incident o a).star L) ↔ 0 < o.p := by
  have h := (sign_zero (compression_sign L hx.le o.G_gt.le)).mpr he
  constructor
  · rintro ⟨a,ha,k⟩
    apply o.pressure.lt_of_ne
    intro hp
    have hm := margin_strict L hx a.g.exponent.le o.G_gt.le (ha.allowed.2.2 hp.symm)
    rw [h] at hm
    exact not_le.mpr hm ((pressure_ge_iff ha L (o.rise.trans hx)).mp k)
  · intro hp
    have hg : o.G ∈ o.allowed := ⟨o.G_gt,le_rfl,fun k => (hp.ne' k).elim⟩
    exact ⟨o.material o.G hg,Shot.fits hg,
      (pressure_ge_iff (Shot.fits hg) L (o.rise.trans hx)).mpr h.ge⟩

end Kasumi.Impact.Gauge
#print axioms Kasumi.Impact.Gauge.compression_upper
#print axioms Kasumi.Impact.Gauge.rule_upper
#print axioms Kasumi.Impact.Gauge.ordered_upper
#print axioms Kasumi.Impact.Gauge.guard_iff
#print axioms Kasumi.Impact.Gauge.endpoint_one
#print axioms Kasumi.Impact.Gauge.endpoint_cap
