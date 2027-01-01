import bath_fixed
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Normal motion driven by net heat. The clipped forcing used during
construction is inactive on the physical solution. -/
noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory

def Stroke (G q : ℝ → ℝ) : Prop :=
  ∀ t ∈ slab, q t = (∫ s in (0:ℝ)..t, clip (G s - q s ^ 2 / 2)) / 8

variable {G q : ℝ → ℝ}

theorem stroke_primitive {f : ℝ → ℝ} (hc : ContinuousOn f slab)
    (hp : ∀ t ∈ slab, 0 < t → 0 < f t) :
    StrictMonoOn (fun t => ∫ s in (0:ℝ)..t, f s) slab := by
  intro s hs t ht hst
  have hu := hc.mono (Icc_subset_Icc hs.1 ht.2)
  have hi : 0 < ∫ x in s..t, f x :=
    intervalIntegral.integral_pos hst hu
      (fun x hx => (hp x ⟨hs.1.trans hx.1.le,hx.2.trans ht.2⟩ (hs.1.trans_lt hx.1)).le)
      ⟨t,⟨hst.le,le_rfl⟩,hp t ht (hs.1.trans_lt hst)⟩
  have he := intervalIntegral.integral_add_adjacent_intervals
    ((hc.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1 (μ := volume))
    (hu.intervalIntegrable_of_Icc hst.le)
  exact (lt_add_of_pos_right _ hi).trans_eq he

theorem stroke_bounds (hc : ContinuousOn G slab) (hq : Continuous q) (hz : G 0 = 0)
    (hm : StrictMonoOn G slab) (hu : ∀ t ∈ slab, G t < 1) (hs : Stroke G q) :
    (∀ t ∈ slab, q t ∈ Icc (0:ℝ) (t * G t / 8)) ∧
    (∀ t ∈ slab, G t - q t ^ 2 / 2 ∈ Ico (127 * G t / 128) (1:ℝ)) ∧
    StrictMonoOn q slab ∧ StrictMonoOn (fun t => ∫ s in (0:ℝ)..t, q s) slab := by
  have ho : (0:ℝ) ∈ slab := ⟨le_rfl,zero_le_one⟩
  have hn (t : ℝ) (ht : t ∈ slab) : 0 ≤ G t :=
    hz.symm.le.trans (hm.monotoneOn ho ht ht.1)
  let F := fun s => clip (G s - q s ^ 2 / 2)
  have hclip : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
  have hf : ContinuousOn F slab :=
    hclip.comp_continuousOn (hc.sub ((hq.pow 2).div_const 2).continuousOn)
  have hv (t : ℝ) (ht : t ∈ slab) : q t ∈ Icc (0:ℝ) (t * G t / 8) := by
    rw [hs t ht]
    refine ⟨div_nonneg (intervalIntegral.integral_nonneg ht.1
      (fun _ _ => (clipped _).1)) (by norm_num),?_⟩
    have hb : (∫ s in (0:ℝ)..t, F s) ≤ ∫ _ in (0:ℝ)..t, G t := by
      refine intervalIntegral.integral_mono_on ht.1
        ((hf.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)
        intervalIntegrable_const ?_
      intro s hst
      have hh := hm.monotoneOn (show s ∈ slab from ⟨hst.1,hst.2.trans ht.2⟩) ht hst.2
      exact max_le (hn t ht) ((min_le_right _ _).trans
        ((sub_le_self _ (div_nonneg (sq_nonneg (q s)) (by norm_num))).trans hh))
    simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hb
    exact div_le_div_of_nonneg_right hb (by norm_num)
  have hh (t : ℝ) (ht : t ∈ slab) :
      G t - q t ^ 2 / 2 ∈ Ico (127 * G t / 128) (1:ℝ) := by
    have hv' := hv t ht
    have hb : q t ≤ G t / 8 :=
      hv'.2.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_left (hn t ht) ht.2)
        (by norm_num))
    have hg : G t * G t ≤ G t := mul_le_of_le_one_left (hn t ht) (hu t ht).le
    exact ⟨by nlinarith only [pow_le_pow_left₀ hv'.1 hb 2,hg],
      lt_of_le_of_lt (sub_le_self _ (div_nonneg (sq_nonneg (q t)) (by norm_num))) (hu t ht)⟩
  have hm' : StrictMonoOn q slab := by
    have hp : ∀ t ∈ slab, 0 < t → 0 < F t := by
      intro t ht h
      have hg := hz.symm.trans_lt (hm ho ht h)
      have he : 0 < G t - q t ^ 2 / 2 := by linarith only [(hh t ht).1,hg]
      exact lt_of_lt_of_le (lt_min one_pos he) (le_max_right _ _)
    intro s a t b h
    rw [hs s a,hs t b]
    exact div_lt_div_of_pos_right (stroke_primitive hf hp a b h) (by norm_num)
  have hq₀ : q 0 = 0 := by simp [hs 0 ho]
  exact ⟨hv,hh,hm',stroke_primitive hq.continuousOn
    (fun _ ht h => hq₀.symm.trans_lt (hm' ho ht h))⟩

theorem stroke_lower (hc : ContinuousOn G slab) (hq : Continuous q) (hz : G 0 = 0)
    (hm : StrictMonoOn G slab) (hu : ∀ t ∈ slab, G t < 1) (hs : Stroke G q)
    {m : ℝ} (hl : ∀ t ∈ slab, m*t ≤ G t) {t : ℝ} (ht : t ∈ slab) :
    127*m*t^2/2048 ≤ q t ∧ 127*m*t^3/6144 ≤ ∫ s in (0:ℝ)..t, q s := by
  have hh := (stroke_bounds hc hq hz hm hu hs).2.1
  have hclip : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
  have hf : ContinuousOn (fun s => clip (G s - q s ^ 2 / 2)) slab :=
    hclip.comp_continuousOn (hc.sub ((hq.pow 2).div_const 2).continuousOn)
  have hv (u : ℝ) (hu' : u ∈ slab) : 127*m*u^2/2048 ≤ q u := by
    have h₁ : Continuous (fun s : ℝ => 127*m/128*s) := by fun_prop
    have hi : (∫ s in (0:ℝ)..u, 127*m/128*s) ≤
        ∫ s in (0:ℝ)..u, clip (G s - q s ^ 2 / 2) := by
      refine intervalIntegral.integral_mono_on hu'.1 (h₁.intervalIntegrable _ _)
        ((hf.mono (Icc_subset_Icc le_rfl hu'.2)).intervalIntegrable_of_Icc hu'.1) ?_
      intro s hsu
      have h : s ∈ slab := ⟨hsu.1,hsu.2.trans hu'.2⟩
      rw [clip,min_eq_right (hh s h).2.le]
      exact le_trans (by linarith only [(hh s h).1,hl s h]) (le_max_right _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => 127*m/256*x^2) _ (h₁.intervalIntegrable _ _)] at hi
    · rw [hs _ hu']
      linarith only [hi]
    · intro x _
      apply (((hasDerivAt_id' x).pow 2).const_mul (127*m/256)).congr_deriv
      norm_num
      ring
  refine ⟨hv t ht,?_⟩
  have h₂ : Continuous (fun s : ℝ => 127*m*s^2/2048) := by fun_prop
  have hi : (∫ s in (0:ℝ)..t, 127*m*s^2/2048) ≤ ∫ s in (0:ℝ)..t, q s :=
    intervalIntegral.integral_mono_on ht.1 (h₂.intervalIntegrable _ _)
      (hq.intervalIntegrable _ _) (fun x hx => hv x ⟨hx.1,hx.2.trans ht.2⟩)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => 127*m/6144*x^3) _ (h₂.intervalIntegrable _ _)] at hi
  · linarith only [hi]
  · intro x _
    apply (((hasDerivAt_id' x).pow 3).const_mul (127*m/6144)).congr_deriv
    norm_num
    ring

end Kasumi.Bath
end
#print axioms Kasumi.Bath.stroke_primitive
#print axioms Kasumi.Bath.stroke_bounds
#print axioms Kasumi.Bath.stroke_lower
