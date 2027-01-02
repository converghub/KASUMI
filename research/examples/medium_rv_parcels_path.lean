import medium_vf_history

/-! A material label compresses up to s, then expands to at least its
initial specific volume. Heat input may vanish throughout expansion. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels
open Set HeatPath

structure Cycle (s T g : ℝ) (v d e q : ℝ → ℝ) : Prop where
  law : FirstLaw 0 T g v d e q
  start : 0 < s
  stop : s < T
  exponent : 0 < g
  compress : ∀ t ∈ Ioo 0 s, d t < 0
  expand : ∀ t ∈ Ioo s T, 0 < d t
  recover : v 0 ≤ v T
  nonneg : ∀ t ∈ Icc 0 T, 0 ≤ q t
  heat : ∀ t ∈ Ioo 0 s, 0 < q t

def bias (T g : ℝ) (v e q : ℝ → ℝ) (t : ℝ) :=
  HeatPath.excess 0 t g v e - ∫ r in (0:ℝ)..t, q (min T (max r 0))

variable {s T g t : ℝ} {v d e q : ℝ → ℝ}

theorem bias_eq (ht : t ∈ Icc 0 T) :
    bias T g v e q t = HeatPath.excess 0 t g v e - ∫ r in (0:ℝ)..t, q r := by
  rw [bias, clipped_integral_eq q ht]

theorem bias_rate (h : FirstLaw 0 T g v d e q) (ht : t ∈ Icc 0 T) :
    HasDerivAt (bias T g v e q) (-g * HeatPath.excess 0 t g v e * d t / v t) t := by
  have hv := h.pos t ht
  have hz := h.pos 0 (left_mem_Icc.mpr h.order)
  have hn : v 0 / v t ≠ 0 := by positivity
  have hp := (((hasDerivAt_const t (v 0)).div (h.volume t ht) hv.ne').rpow_const
    (p := g) (.inl hn)).mul_const (e 0)
  refine (((h.energy t ht).sub hp).sub (clipped_integral_rate h.source ht)).congr_deriv ?_
  unfold HeatPath.excess
  rw [Real.rpow_sub_one hn]
  field_simp
  ring

theorem law_prefix (h : FirstLaw 0 T g v d e q) (ht : t ∈ Icc 0 T) :
    FirstLaw 0 t g v d e q := by
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  exact ⟨ht.1, fun r hr => h.pos r (sub hr), fun r hr => h.volume r (sub hr),
    fun r hr => h.energy r (sub hr), h.source.mono sub⟩

theorem factor_cont (h : FirstLaw 0 T g v d e q) :
    ContinuousOn (HeatPath.factor T g v) (Icc 0 T) := by
  have hv : ContinuousOn v (Icc 0 T) := fun r hr =>
    (h.volume r hr).continuousAt.continuousWithinAt
  exact (hv.div_const _).rpow_const fun r hr =>
    .inl (div_pos (h.pos r hr) (h.pos T (right_mem_Icc.mpr h.order))).ne'

theorem excess_pos (h : Cycle s T g v d e q) (ht : t ∈ Ioc 0 T) :
    0 < HeatPath.excess 0 t g v e := by
  have p := law_prefix h.law (Ioc_subset_Icc_self ht)
  have hf (r) (hr : r ∈ Icc 0 t) : 0 < HeatPath.factor t g v r :=
    Real.rpow_pos_of_pos (div_pos (p.pos r hr) (p.pos t (right_mem_Icc.mpr ht.1.le))) _
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min ht.1 h.start)
  have hb : r ∈ Icc 0 t := ⟨hr.le, (lt_min_iff.mp hr').1.le⟩
  have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ => (0:ℝ)) ht.1 continuousOn_const ((factor_cont p).mul p.source)
    (fun x hx => mul_nonneg (hf x (Ioc_subset_Icc_self hx)).le
      (h.nonneg x ⟨hx.1.le, hx.2.trans ht.2⟩))
    ⟨r, hb, mul_pos (hf r hb) (h.heat r ⟨hr, (lt_min_iff.mp hr').2⟩)⟩
  rw [history_identity p]
  simpa using hi

theorem bias_end (h : Cycle s T g v d e q) : bias T g v e q T < 0 := by
  have ha : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right h.stop.le
  have hb : Icc s T ⊆ Icc 0 T := Icc_subset_Icc_left h.start.le
  have hv : ContinuousOn v (Icc 0 T) := fun r hr =>
    (h.law.volume r hr).continuousAt.continuousWithinAt
  have a : StrictAntiOn v (Icc 0 s) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (hv.mono ha) ?_
    intro r hr
    rw [(h.law.volume r (ha (interior_subset hr))).deriv]
    rw [interior_Icc] at hr
    exact h.compress r hr
  have b : StrictMonoOn v (Icc s T) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (hv.mono hb) ?_
    intro r hr
    rw [(h.law.volume r (hb (interior_subset hr))).deriv]
    rw [interior_Icc] at hr
    exact h.expand r hr
  have hT := right_mem_Icc.mpr h.law.order
  have hp := h.law.pos T hT
  have hw (r) (hr : r ∈ Icc 0 T) : HeatPath.factor T g v r ≤ 1 := by
    refine Real.rpow_le_one (div_pos (h.law.pos r hr) hp).le ((div_le_one hp).mpr ?_) h.exponent.le
    rcases le_total r s with hs|hs
    · exact (a.antitoneOn (left_mem_Icc.mpr h.start.le) ⟨hr.1,hs⟩ hr.1).trans h.recover
    · exact b.monotoneOn ⟨hs,hr.2⟩ (right_mem_Icc.mpr h.stop.le) hr.2
  obtain ⟨r,hr,hr'⟩ := exists_between h.start
  have hrT := ha (show r ∈ Icc 0 s from ⟨hr.le,hr'.le⟩)
  have hs : v r < v T := (a (left_mem_Icc.mpr h.start.le) ⟨hr.le,hr'.le⟩ hr).trans_le h.recover
  have hw' : HeatPath.factor T g v r < 1 :=
    Real.rpow_lt_one (div_pos (h.law.pos r hrT) hp).le ((div_lt_one hp).mpr hs) h.exponent
  have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (g := fun _ => (0:ℝ)) (h.start.trans h.stop)
    (((factor_cont h.law).sub continuousOn_const).mul h.law.source) continuousOn_const
    (fun x hx => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hw x (Ioc_subset_Icc_self hx)))
      (h.nonneg x (Ioc_subset_Icc_self hx)))
    ⟨r,hrT,mul_neg_of_neg_of_pos (sub_neg.mpr hw') (h.heat r ⟨hr,hr'⟩)⟩
  rw [bias_eq hT, history_gap h.law]
  simpa using hi

structure Profile (s T : ℝ) (f : ℝ → ℝ) : Prop where
  start : 0 < s
  stop : s < T
  cont : ContinuousOn f (Icc 0 T)
  zero : f 0 = 0
  rise : StrictMonoOn f (Icc 0 s)
  fall : StrictAntiOn f (Icc s T)
  last : f T < 0

theorem bias_profile (h : Cycle s T g v d e q) : Profile s T (bias T g v e q) := by
  have hc : ContinuousOn (bias T g v e q) (Icc 0 T) := fun _ ht =>
    (bias_rate h.law ht).continuousAt.continuousWithinAt
  have ha : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right h.stop.le
  have hb : Icc s T ⊆ Icc 0 T := Icc_subset_Icc_left h.start.le
  refine ⟨h.start,h.stop,hc,?_,?_,?_,bias_end h⟩
  · have hv := h.law.pos 0 (left_mem_Icc.mpr h.law.order)
    simp [bias, HeatPath.excess, div_self hv.ne']
  · refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc.mono ha) ?_
    intro r hr
    have ht := ha (interior_subset hr)
    rw [(bias_rate h.law ht).deriv]
    rw [interior_Icc] at hr
    exact div_pos (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (neg_neg_of_pos h.exponent)
      (excess_pos h ⟨hr.1,ht.2⟩)) (h.compress r hr)) (h.law.pos r ht)
  · refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc.mono hb) ?_
    intro r hr
    have ht := hb (interior_subset hr)
    rw [(bias_rate h.law ht).deriv]
    rw [interior_Icc] at hr
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_neg_of_pos h.exponent)
        (excess_pos h ⟨h.start.trans hr.1,ht.2⟩)) (h.expand r hr)) (h.law.pos r ht)

variable {f : ℝ → ℝ}

theorem profile_bound (h : Profile s T f) (ht : t ∈ Icc 0 T) :
    ‖f t‖ ≤ f s - f T := by
  have hs : 0 < f s := h.zero ▸ h.rise (left_mem_Icc.mpr h.start.le)
    (right_mem_Icc.mpr h.start.le) h.start
  have h0 := h.zero
  have hT := h.last
  rw [Real.norm_eq_abs, abs_le]
  rcases le_total t s with hr|hr
  · have ha := h.rise.monotoneOn (left_mem_Icc.mpr h.start.le) ⟨ht.1,hr⟩ ht.1
    have hb := h.rise.monotoneOn ⟨ht.1,hr⟩ (right_mem_Icc.mpr h.start.le) hr
    constructor <;> linarith
  · have ha := h.fall.antitoneOn (left_mem_Icc.mpr h.stop.le) ⟨hr,ht.2⟩ hr
    have hb := h.fall.antitoneOn ⟨hr,ht.2⟩ (right_mem_Icc.mpr h.stop.le) ht.2
    constructor <;> linarith

theorem profile_reversal (h : Profile s T f) :
    ∃ r ∈ Ioo s T, f r = 0 ∧ (∀ t ∈ Ioo 0 r, 0 < f t) ∧ (∀ t ∈ Ioc r T, f t < 0) := by
  have hs := h.rise (left_mem_Icc.mpr h.start.le) (right_mem_Icc.mpr h.start.le) h.start
  rw [h.zero] at hs
  obtain ⟨r,hr,hz⟩ := intermediate_value_Icc' h.stop.le
    (h.cont.mono (Icc_subset_Icc_left h.start.le))
    (show (0:ℝ) ∈ Icc _ _ from ⟨h.last.le,hs.le⟩)
  refine ⟨r, ⟨hr.1.lt_of_ne (by intro e; rw [← e] at hz; exact hs.ne' hz),
    hr.2.lt_of_ne (by intro e; rw [e] at hz; exact h.last.ne hz)⟩, hz, ?_, ?_⟩
  · intro t ht
    rcases le_total t s with ha|ha
    · exact h.zero ▸ h.rise (left_mem_Icc.mpr h.start.le) ⟨ht.1.le,ha⟩ ht.1
    · exact hz ▸ h.fall ⟨ha,ht.2.le.trans hr.2⟩ hr ht.2
  · intro t ht
    exact hz ▸ h.fall hr ⟨hr.1.trans ht.1.le,ht.2⟩ ht.1

theorem profile_unique (h : Profile s T f) : ∃! r : ℝ, r ∈ Ioc 0 T ∧ f r = 0 := by
  obtain ⟨r,hr,hz,ha,hb⟩ := profile_reversal h
  refine ⟨r, ⟨⟨h.start.trans hr.1,hr.2.le⟩,hz⟩,?_⟩
  rintro t ⟨ht,he⟩
  rcases lt_trichotomy t r with hl|hl|hl
  · exact ((ha t ⟨ht.1,hl⟩).ne' he).elim
  · exact hl
  · exact ((hb t ⟨hl,ht.2⟩).ne he).elim

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.bias_eq
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.bias_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.law_prefix
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.factor_cont
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.excess_pos
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.bias_end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.bias_profile
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.profile_bound
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.profile_reversal
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.profile_unique
