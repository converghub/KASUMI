import ImpactEntropicEnds
import ImpactEntropicSlope

/-! For every ordered exponent pair there is exactly one positive
compression strength with equal entropy fluxes. The crossing is
transverse. The physical domain at fixed pressure may truncate it. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Set Echo

variable {g h x y : ℝ}

theorem early_rise (p : Range g h x) (hs : 0 ≤ score g h x) : 0 < D g h x := by
  have hh := (zero_lt_one.trans p.first).trans p.order
  have hi := inc p.width (fun t ht => D_deriv p.first p.order ht.1
    ((mul_le_mul_of_nonneg_left ht.2 hh.le).trans_lt p.sound)) (fun t ht =>
    (rate_sign (show Range g h t from ⟨p.first,p.order,ht.1,
      (mul_lt_mul_of_pos_left ht.2 hh).trans p.sound⟩)).1.mpr
      (hs.trans_lt (score_drop p ht.1 ht.2)))
  rwa [D_zero] at hi

theorem crossed_rate (p : Range g h x) (hx : D g h x ≤ 0) : rate g h x < 0 :=
  (rate_sign p).2.mpr (lt_of_not_ge (fun h' => not_le.mpr (early_rise p h') hx))

theorem late_drop (p : Range g h y) (hx : 0 < x) (hy : x < y)
    (hs : D g h x ≤ 0) : D g h y < D g h x := by
  have hh := (zero_lt_one.trans p.first).trans p.order
  have q : Range g h x := ⟨p.first,p.order,hx,(mul_lt_mul_of_pos_left hy hh).trans p.sound⟩
  have hd (t) (ht : t ∈ Icc x y) := (D_deriv p.first p.order (hx.le.trans ht.1)
    ((mul_le_mul_of_nonneg_left ht.2 hh.le).trans_lt p.sound)).neg
  have hm (t) (ht : t ∈ Ioo x y) : Range g h t :=
    ⟨p.first,p.order,hx.trans ht.1,(mul_lt_mul_of_pos_left ht.2 hh).trans p.sound⟩
  have h₀ := inc hy hd (fun t ht => neg_pos.mpr
    ((rate_sign (hm t ht)).2.mpr ((score_drop (hm t ht) hx ht.1).trans
      ((rate_sign q).2.mp (crossed_rate q hs)))))
  exact neg_lt_neg_iff.mp h₀

theorem later_lower (p : Range g h y) (hx : 0 < x) (hy : x < y) (hs : F h x ≤ F g x) :
    F h y < F g y := by
  have hh := (zero_lt_one.trans p.first).trans p.order
  have hw := (mul_lt_mul_of_pos_left hy hh).trans p.sound
  have hi : D g h x ≤ 0 := by
    rw [D_formula hw]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (sub_nonneg.mpr hw.le)
  have ht := (late_drop p hx hy hi).trans_le hi
  rw [D_formula p.sound,div_lt_iff₀ (sub_pos.mpr p.sound),zero_mul] at ht
  exact sub_neg.mp ht

def critical (hg : 1 < g) (hh : g < h) := Classical.choose (root_exists hg hh)

variable (hg : 1 < g) (hh : g < h)

theorem critical_spec :
    critical hg hh ∈ Ioo (weakEdge g h) (1/h) ∧ F g (critical hg hh) = F h (critical hg hh) :=
  Classical.choose_spec (root_exists hg hh)

theorem critical_range : Range g h (critical hg hh) :=
  ⟨hg,hh,(edges hg hh).1.trans (critical_spec hg hh).1.1,
    (mul_lt_mul_of_pos_left (critical_spec hg hh).1.2 ((zero_lt_one.trans hg).trans hh)).trans_eq
      (mul_one_div_cancel ((zero_lt_one.trans hg).trans hh).ne')⟩

theorem transition (hx : 0 < x) (hs : h*x < 1) :
    (F g x < F h x ↔ x < critical hg hh) ∧
    (F g x = F h x ↔ x = critical hg hh) ∧
    (F h x < F g x ↔ critical hg hh < x) := by
  have q := critical_range hg hh
  have hi := (critical_spec hg hh).2
  have l (hl : x < critical hg hh) : F g x < F h x :=
    lt_of_not_ge (fun h₀ => hi.not_gt (later_lower q hx hl h₀))
  have r (hr : critical hg hh < x) : F h x < F g x :=
    later_lower ⟨hg,hh,hx,hs⟩ q.width hr hi.ge
  rcases lt_trichotomy x (critical hg hh) with h₀|rfl|h₀
  · exact ⟨iff_of_true (l h₀) h₀,iff_of_false (l h₀).ne h₀.ne,
      iff_of_false (l h₀).asymm h₀.asymm⟩
  · exact ⟨iff_of_false hi.not_lt (lt_irrefl _),iff_of_true hi rfl,
      iff_of_false hi.not_gt (lt_irrefl _)⟩
  exact ⟨iff_of_false (r h₀).asymm h₀.asymm,iff_of_false (r h₀).ne' h₀.ne',
    iff_of_true (r h₀) h₀⟩

include hg hh in
theorem unique_crossing : ∃! x, x ∈ Ioo (0:ℝ) (1/h) ∧ F g x = F h x := by
  have hh' := (zero_lt_one.trans hg).trans hh
  refine ⟨critical hg hh,⟨⟨(critical_range hg hh).width,(critical_spec hg hh).1.2⟩,
    (critical_spec hg hh).2⟩,fun x hx => ?_⟩
  exact (transition hg hh hx.1.1 ((mul_lt_mul_of_pos_left hx.1.2 hh').trans_eq
    (mul_one_div_cancel hh'.ne'))).2.1.mp hx.2

theorem transverse :
    let c := critical hg hh
    ∃ s < (0:ℝ), HasDerivAt (fun x => F h x - F g x) s c := by
  let c := critical hg hh
  have q := critical_range hg hh
  have h₀ : D g h c = 0 := by
    rw [D_formula q.sound,(critical_spec hg hh).2,sub_self,zero_div]
  have hh' := (zero_lt_one.trans hg).trans hh
  have hi := (D_deriv hg hh q.width.le q.sound).mul (((hasDerivAt_id' c).const_mul h).const_sub 1)
  refine ⟨rate g h c * (1-h*c),mul_neg_of_neg_of_pos (crossed_rate q h₀.le)
    (sub_pos.mpr q.sound),?_⟩
  have hk : HasDerivAt (fun t => D g h t*(1-h*t)) (rate g h c*(1-h*c)) c := by
    apply hi.congr_deriv
    rw [h₀,zero_mul,add_zero]
  apply hk.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds (critical_spec hg hh).1.2] with t ht
  have he := (mul_lt_mul_of_pos_left (show t < 1/h from ht) hh').trans_eq
    (mul_one_div_cancel hh'.ne')
  rw [D_formula he,div_mul_cancel₀ _ (sub_pos.mpr he).ne']

variable {o : Shot} {a b : Fluid}

theorem production_order (ha : Fits o a) (hb : Fits o b) (hab : a.g.γ < b.g.γ) :
    let c := critical a.g.exponent hab
    (a.production o.d < b.production o.d ↔ halfWidth o < c) ∧
    (a.production o.d = b.production o.d ↔ halfWidth o = c) ∧
    (b.production o.d < a.production o.d ↔ c < halfWidth o) := by
  dsimp only
  rw [production_formula ha,production_formula hb,mul_lt_mul_iff_of_pos_left (unit_positive o),
    mul_right_inj' (unit_positive o).ne',mul_lt_mul_iff_of_pos_left (unit_positive o)]
  exact transition a.g.exponent hab (positive o) (admissible hb)

theorem weak_identifies (ha : Fits o a) (hb : Fits o b)
    (hw : (1+2*o.G)*halfWidth o ≤ 1) :
    (a.production o.d < b.production o.d ↔ a.g.γ < b.g.γ) ∧
    (a.production o.d = b.production o.d ↔ a = b) := by
  have hl (f k : Fluid) (hf : Fits o f) (hk : Fits o k) (h : f.g.γ < k.g.γ) :
      f.production o.d < k.production o.d := by
    rw [production_formula hf,production_formula hk]
    exact mul_lt_mul_of_pos_left (weak_order (shapes hk h) ((mul_le_mul_of_nonneg_right
      (by linarith only [hf.allowed.2.1,hk.allowed.2.1] : 1+f.g.γ+k.g.γ ≤ 1+2*o.G)
      (positive o).le).trans hw)) (unit_positive o)
  have he : a = b → a.production o.d = b.production o.d := fun h => by rw [h]
  rcases lt_trichotomy a.g.γ b.g.γ with h|h|h
  · exact ⟨iff_of_true (hl _ _ ha hb h) h,⟨fun e => ((hl _ _ ha hb h).ne e).elim,he⟩⟩
  · rw [ha.unique hb h]
    simp
  exact ⟨iff_of_false (hl _ _ hb ha h).asymm h.asymm,
    ⟨fun e => ((hl _ _ hb ha h).ne' e).elim,he⟩⟩

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.early_rise
#print axioms Kasumi.Impact.Entropic.crossed_rate
#print axioms Kasumi.Impact.Entropic.late_drop
#print axioms Kasumi.Impact.Entropic.later_lower
#print axioms Kasumi.Impact.Entropic.critical_spec
#print axioms Kasumi.Impact.Entropic.critical_range
#print axioms Kasumi.Impact.Entropic.transition
#print axioms Kasumi.Impact.Entropic.unique_crossing
#print axioms Kasumi.Impact.Entropic.transverse
#print axioms Kasumi.Impact.Entropic.production_order
#print axioms Kasumi.Impact.Entropic.weak_identifies
