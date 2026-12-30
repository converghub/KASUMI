import ImpactPolicy

/-! Exact attainability over arbitrary probe catalogues. The best probe
need not exist. A terminating, data-dependent procedure cannot attain a
strict infimum by taking successively better probes. -/
noncomputable section
namespace Kasumi.Impact.Shot
open Set Filter
open scoped Topology

variable {o : Shot} {I : Type} (p : I → o.Probe)

theorem continuous_breadth (o : Shot) : Continuous o.breadth := by
  have h : Continuous o.edge := continuous_const.max (continuous_const.sub continuous_id)
  exact continuous_const.sub (o.continuous_closed.comp_continuous h o.edge_ge)

theorem width_for {e : ℝ} (he : 0 ≤ e) (h : e < o.radius) :
    ∃ w, 0 ≤ w ∧ w < o.G - 1 ∧ o.breadth w = 2*e := by
  have hg := sub_nonneg.mpr o.G_gt.le
  have mx := o.saturation (le_refl (o.G-1))
  obtain ⟨w,⟨l,r⟩,v⟩ := intermediate_value_Icc hg o.continuous_breadth.continuousOn
    (show 2*e ∈ Icc (o.breadth 0) (o.breadth (o.G-1)) from
      ⟨by rw [o.width_zero]; linarith only [he],by linarith only [h,mx]⟩)
  refine ⟨w,l,r.lt_of_ne ?_,v⟩
  intro hw
  rw [hw] at v
  linarith only [h,mx,v]

def expected (q : o.Probe) (g : ℝ) := o.K + (g + 1)/2*(q.rise-o.d)

theorem probe_at (q : o.Probe) (g : ℝ) : o.infer q.rise (expected q g) = g := by
  rw [infer,expected,add_sub_cancel_left]
  field_simp [sub_ne_zero.mpr q.distinct]

theorem neighborhood (D : Policy I) {r : ℝ} (hr : ∀ i, r < o.noise (p i)) (g : ℝ) :
    ∃ u δ, r < δ ∧ ∀ a, Fits o a → |g-a.g.γ| < δ → Outputs p a u D := by
  induction D with
  | report x => exact ⟨x,r+1,lt_add_one _,fun _ _ _ => rfl⟩
  | measure i next ih =>
    obtain ⟨u,s,hs,m⟩ := ih (expected (p i) g)
    refine ⟨u,min (o.noise (p i)) s,lt_min (hr i) hs,fun a ha h => ?_⟩
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
    refine ⟨_,?_,m a ha h₂⟩
    rw [ha.error_iff (p i).distinct,probe_at]
    exact h₁.le

theorem extend_local {D : Policy I} {e u g δ : ℝ} (h : Guarantees p D e)
    (hu : ∀ a, Fits o a → |g-a.g.γ| < δ → Outputs p a u D)
    {y : ℝ} (hy : y ∈ Icc 1 o.G) (hδ : |g-y| < δ) :
    |u - o.closed y| ≤ e := by
  have c : Continuous (o.blend y) := by unfold blend; fun_prop
  have t : Tendsto (o.blend y) (𝓝[<] 1) (𝓝 y) := by
    simpa [blend] using (c.continuousWithinAt (s := Iio 1) (x := 1)).tendsto
  apply le_of_tendsto ((tendsto_const_nhds.sub (o.blend_limit hy)).abs)
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 from zero_lt_one),
    (tendsto_const_nhds.sub t).abs.eventually (gt_mem_nhds hδ)] with s hs hn
  have hm := o.blend_mem hy hs
  have he := h _ (fits hm) u (hu _ (fits hm) hn)
  rw [(fits hm).heat] at he
  rw [o.closed_eq hm.1]
  exact he

theorem attainable (e : ℝ) :
    (∃ D, Guarantees p D e) ↔ o.radius ≤ e ∨ ∃ i, o.risk (p i) ≤ e := by
  constructor
  · rintro ⟨D,he⟩
    by_contra! hn
    obtain ⟨hsmall,hall⟩ := hn
    obtain ⟨x,hx⟩ := o.exists_exponent
    obtain ⟨u,hu⟩ := terminates p D (o.material x hx)
    have hnn := (abs_nonneg _).trans (he _ (fits hx) u hu)
    obtain ⟨w,hw,hg,hb⟩ := width_for hnn hsmall
    have hr (i : I) : w/2 < o.noise (p i) := by
      by_contra! ha
      have hl := o.width_mono (show 2 * o.noise (p i) ≤ w by linarith only [ha])
      have hh := hall i
      rw [risk] at hh
      linarith only [hh,hl,hb]
    obtain ⟨v,δ,hd,hv⟩ := neighborhood p D hr (o.G-w/2)
    obtain ⟨w',hl,ht⟩ := exists_between
      (lt_min hg (show w < w/2+δ by linarith only [hd]))
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ht
    have hi := extend_local p he hv (y := o.G) ⟨o.G_gt.le,le_rfl⟩
      (by rw [abs_lt]; constructor <;> linarith only [hd,hw])
    have lo := extend_local p he hv (y := o.G-w') ⟨by linarith only [h₁],
      sub_le_self _ (hw.trans hl.le)⟩
      (by rw [abs_lt]; constructor <;> linarith only [h₂,hl,hd,hw])
    have slope := o.resolution_strict hl hg
    rw [hb,breadth,edge,max_eq_right (by linarith only [h₁] : 1 ≤ o.G-w'),←o.closed_cap] at slope
    linarith only [slope,(abs_le.mp hi).1,(abs_le.mp lo).2]
  rintro (h|⟨i,h⟩)
  · refine ⟨.report o.center,fun a ha v hv => ?_⟩
    change v = o.center at hv
    rw [hv]
    exact (o.minimax.1 a ha).trans h
  exact ⟨_,fun a ha v hv => (single_guarantee p i a ha v hv).trans h⟩

theorem exact_iff :
    (∃ D, Guarantees p D 0) ↔ ∃ i, (p i).error = 0 := by
  rw [attainable,or_iff_right (not_le.mpr o.radius_pos)]
  apply exists_congr
  intro i
  refine ⟨fun h => ?_,fun h => (risk_zero _ h).le⟩
  by_contra hn
  have hp := lt_of_le_of_ne (p i).nonneg (Ne.symm hn)
  have hv : 0 < o.noise (p i) := div_pos (by positivity) (abs_pos.mpr
    (sub_ne_zero.mpr (p i).distinct))
  have ha := o.resolution_strict (mul_pos (by norm_num : (0:ℝ) < 2) hv)
    (sub_pos.mpr o.G_gt)
  rw [o.width_zero] at ha
  exact (not_le.mpr (half_pos ha)) h

end Kasumi.Impact.Shot
#print axioms Kasumi.Impact.Shot.continuous_breadth
#print axioms Kasumi.Impact.Shot.width_for
#print axioms Kasumi.Impact.Shot.probe_at
#print axioms Kasumi.Impact.Shot.neighborhood
#print axioms Kasumi.Impact.Shot.extend_local
#print axioms Kasumi.Impact.Shot.attainable
#print axioms Kasumi.Impact.Shot.exact_iff
