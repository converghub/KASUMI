import ImpactTwinCross

/-! A one-variable criterion for two and only two sign changes.
The sign of the derivative is controlled by a strictly decreasing
factor on the common fan, followed by a strictly decreasing outer part. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

variable {l c u r : ℝ} {f g h k : ℝ → ℝ}

def SinglePeak (f : ℝ → ℝ) (l r : ℝ) :=
  ∀ x y z, l ≤ x → x < y → y < z → z ≤ r → f x < f y ∨ f z < f y

def RootSigns (f : ℝ → ℝ) (x y s : ℝ) :=
  (0 < f s ↔ x < s ∧ s < y) ∧ (f s = 0 ↔ s = x ∨ s = y) ∧
    (f s < 0 ↔ s < x ∨ y < s)

theorem one_peak (hu : u ≤ r)
    (he : EqOn f g (Icc l u)) (hd : ∀ t ∈ Icc l u, HasDerivAt g (h t / k t) t)
    (hp : ∀ t ∈ Icc l u, 0 < k t) (hh : StrictAntiOn h (Icc l u))
    (hr : StrictAntiOn f (Icc u r)) : SinglePeak f l r := by
  intro x y z hx hy hz ht
  rcases le_or_gt u y with hy'|hy'
  · exact .inr (hr ⟨hy',hz.le.trans ht⟩ ⟨hy'.trans hz.le,ht⟩ hz)
  have hxy : y ∈ Icc l u := ⟨hx.trans hy.le,hy'.le⟩
  rcases le_or_gt 0 (h y) with hv|hv
  · left
    rw [he ⟨hx,hy.le.trans hy'.le⟩,he hxy]
    have hxy' : Icc x y ⊆ Icc l u := Icc_subset_Icc hx hy'.le
    refine inc hy (fun t h' => hd t (hxy' h')) (fun t h' => ?_)
    have hw := hxy' (Ioo_subset_Icc_self h')
    exact div_pos (hv.trans_lt (hh hw hxy h'.2)) (hp t hw)
  right
  have hk : ∀ t ∈ Ioc y u, f t < f y := by
    intro t ht'
    have hyt : Icc y t ⊆ Icc l u := Icc_subset_Icc hxy.1 ht'.2
    rw [he ⟨hxy.1.trans ht'.1.le,ht'.2⟩,he hxy,←neg_lt_neg_iff]
    refine inc (f := fun t => -g t) ht'.1 (fun v hv' => (hd v (hyt hv')).neg) (fun v hv' => ?_)
    have hw := hyt (Ioo_subset_Icc_self hv')
    exact neg_pos.mpr (div_neg_of_neg_of_pos ((hh hxy hw hv'.1).trans hv) (hp v hw))
  rcases le_or_gt z u with hs|hs
  · exact hk z ⟨hz,hs⟩
  exact (hr ⟨le_rfl,hu⟩ ⟨hs.le,ht⟩ hs).trans (hk u ⟨hy',le_rfl⟩)

theorem root_outside {x y s : ℝ} (h : s < x ∨ y < s) (he : x < y) (hf : f s < 0) :
    RootSigns f x y s := by
  exact ⟨iff_of_false (not_lt.mpr hf.le) (by rcases h with h|h <;> rintro ⟨_,_⟩ <;> order),
    iff_of_false hf.ne (by rcases h with h|h <;> rintro (e|e) <;> order),iff_of_true hf h⟩

theorem two_roots (hc : c ∈ Ioo l r) (hl : f l < 0) (hm : 0 < f c) (hr : f r < 0)
    (hf : ContinuousOn f (Icc l r)) (hp : SinglePeak f l r) :
    ∃ x ∈ Ioo l c, ∃ y ∈ Ioo c r, ∀ s ∈ Icc l r, RootSigns f x y s := by
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hc.1.le
    (hf.mono (Icc_subset_Icc le_rfl hc.2.le)) (show (0:ℝ) ∈ Icc (f l) (f c) from ⟨hl.le,hm.le⟩)
  obtain ⟨y,hy,hg⟩ := intermediate_value_Icc' hc.2.le
    (hf.mono (Icc_subset_Icc hc.1.le le_rfl)) (show (0:ℝ) ∈ Icc (f r) (f c) from ⟨hr.le,hm.le⟩)
  have hlx := hx.1.lt_of_ne (fun e => hl.ne ((congrArg f e).trans he))
  have hxc := hx.2.lt_of_ne (fun e => hm.ne (he.symm.trans (congrArg f e)))
  have hcy := hy.1.lt_of_ne (fun e => hm.ne' ((congrArg f e).trans hg))
  have hyr := hy.2.lt_of_ne (fun e => hr.ne' (hg.symm.trans (congrArg f e)))
  have hxy := hxc.trans hcy
  refine ⟨x,⟨hlx,hxc⟩,y,⟨hcy,hyr⟩,fun s hs => ?_⟩
  rcases lt_trichotomy s x with h|h|h
  · have h' := hp s x y hs.1 h hxy hy.2
    rw [he,hg,lt_self_iff_false,or_false] at h'
    exact root_outside (.inl h) hxy h'
  · subst s
    simp [RootSigns,he,not_lt.mpr hxy.le]
  rcases lt_trichotomy s y with k|k|k
  · have h' := hp x s y hx.1 h k hy.2
    rw [he,hg,or_self] at h'
    exact ⟨iff_of_true h' ⟨h,k⟩,iff_of_false h'.ne' (not_or.mpr ⟨h.ne',k.ne⟩),
      iff_of_false (not_lt.mpr h'.le) (not_or.mpr ⟨not_lt.mpr h.le,not_lt.mpr k.le⟩)⟩
  · subst s
    simp [RootSigns,hg,not_lt.mpr hxy.le]
  have h' := hp x y s hx.1 hxy k hs.2
  rw [he,hg,lt_self_iff_false,false_or] at h'
  exact root_outside (.inr k) hxy h'

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.one_peak
#print axioms Kasumi.Impact.Echo.root_outside
#print axioms Kasumi.Impact.Echo.two_roots
