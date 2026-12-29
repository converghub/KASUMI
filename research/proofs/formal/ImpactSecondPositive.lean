import ImpactSecondProbe

noncomputable section
namespace Kasumi.Impact.Film.Second
open Coupled Wedge MeasureTheory

/-! Open subsets of the waiting stage witness strict positivity.
The test used for the slip measure is supported on the same joined
cross section as the volume and front terms. -/
open Filter Topology Set

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool) (c : Fin 4)
  (φ : Bool → Scalar)

theorem open_band (ho : S.Oriented) (ht : d.start ≤ w.start) :
    ∃ l r, w.left ≤ l ∧ r ≤ w.right ∧ l < r ∧
      ∀ z : X, z 0 ∈ Ioo w.start 0 → z 1 ∈ Ioo l r → z 2 ∈ Ioo (0:ℝ) 1 →
        0 < term d b S c z := by
  by_cases h : c = 3
  · refine ⟨S.depth,w.right,(w.left_neg.trans S.deep).le,le_rfl,w.right_gt,?_⟩
    intro z hz hx _
    have hm : S.material z = .solid := by
      rw [Stack.material,if_pos (hz.2.trans S.time_pos).le,if_pos hz.2.le,
        if_neg (not_le.mpr (S.deep.trans hx.1)),if_neg (not_le.mpr hx.1)]
    simpa [term,hm,h] using dry_term_pos d S ho z (ht.trans hz.1.le)
  refine ⟨0,S.depth,w.left_neg.le,w.right_gt.le,S.deep,?_⟩
  intro z hz hx hy
  have hm : S.material z = .liquid := by
    rw [Stack.material,if_pos (hz.2.trans S.time_pos).le,if_pos hz.2.le,
      if_neg (not_le.mpr hx.1),if_pos hx.2.le]
  simpa only [term,hm,if_true] using wet_terms_pos d b (liquidZone S z).1 z
    ⟨hy.1.le,hy.2.le⟩ h

theorem amount_pos (ho : S.Oriented) (hn : Nonexpanding S) (ht : d.start ≤ w.start)
    (hp : ContDiff ℝ 1 (φ b)) (hφ : ∀ z, 0 ≤ φ b z) (hd : Detects w φ) :
    0 < amount d w b c (φ b) := by
  obtain ⟨l,r,hl,hr,h,ha⟩ := open_band d w b c ho ht
  obtain ⟨t,ht₁,ht₂⟩ := exists_between w.early
  obtain ⟨x,hx₁,hx₂⟩ := exists_between h
  let p : X := ![t,x,1/2,1/2]
  have hq : (1:ℝ)/2 ∈ Ioo (0:ℝ) 1 := by norm_num
  have inside (k : Slot) {u v : ℝ} (h : p k ∈ Ioo u v) :
      ∀ᶠ z : X in 𝓝 p, z k ∈ Ioo u v :=
    (continuous_apply k).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds h)
  apply (integral_pos_iff_support_of_nonneg_ae (term_ae d w b c ho ht hφ)
    (term_integrable d w b c ho hn ht hp)).mpr
  rw [Measure.restrict_apply' (show MeasurableSet w.box by rw [w.box_eq]; exact measurableSet_Icc)]
  apply Measure.measure_pos_of_mem_nhds volume (x := p)
  filter_upwards [inside 0 (u := w.start) (v := 0) ⟨ht₁,ht₂⟩,
    inside 1 (u := l) (v := r) ⟨hx₁,hx₂⟩,inside 2 hq,inside 3 hq] with z hz hx hy hv
  have hi : w.inside z := ⟨hz.1,hz.2.trans (S.time_pos.trans w.late),
    hl.trans_lt hx.1,hx.2.trans_le hr,hy.1,hy.2,hv⟩
  refine ⟨(mul_pos (hd.interior b z hi) (ha z hz hx hy)).ne',?_⟩
  rw [Window.box,region,Set.mem_setOf_eq,still_pos,still_pos]
  exact ⟨⟨hi.1.le,hi.2.1.le⟩,⟨hi.2.2.1.le,hi.2.2.2.1.le⟩,
    ⟨hy.1.le,hy.2.le⟩,⟨hv.1.le,hv.2.le⟩⟩

theorem component_pos (ho : S.Oriented) (hn : Nonexpanding S) (ht : d.start ≤ w.start)
    (hp : ∀ j, ContDiff ℝ 1 (φ j)) (hφ : ∀ j z, 0 ≤ φ j z) (hd : Detects w φ) :
    0 < component d w c φ :=
  mul_pos zero_lt_two (add_pos (amount_pos d w false c φ ho hn ht (hp false) (hφ false) hd)
    (amount_pos d w true c φ ho hn ht (hp true) (hφ true) hd))

theorem area_pos (hp : ContDiff ℝ 1 (φ false)) (hφ : ∀ z, 0 ≤ φ false z)
    (hd : Detects w φ) :
    0 < seamArea w.start 0 (fun _ => φ false) (still 0) (still S.depth) := by
  obtain ⟨t,hl,hr⟩ := exists_between w.early
  let p : Vec := ![t,1/2,1/2]
  have hq : (1:ℝ)/2 ∈ Ioo (0:ℝ) 1 := by norm_num
  have inside (k : Axis) {u v : ℝ} (h : p k ∈ Ioo u v) :
      ∀ᶠ z : Vec in 𝓝 p, z k ∈ Ioo u v :=
    (continuous_apply k).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds h)
  have h := lip_integrable w.start 0 (still 0) (still S.depth)
    (C := fun _ => φ false) 1 hp.continuous
  have hw (x : ℝ) : width (still 0) (still S.depth) x = S.depth := by simp [width,still_pos]
  apply (integral_pos_iff_support_of_nonneg
    (fun z => mul_nonneg (by rw [hw]; exact S.deep.le) (hφ _)) h).mpr
  rw [Measure.restrict_apply' (show MeasurableSet (footprint w.start 0) from measurableSet_Icc)]
  apply Measure.measure_pos_of_mem_nhds volume (x := p)
  filter_upwards [inside 0 (u := w.start) (v := 0) ⟨hl,hr⟩,inside 1 hq,inside 2 hq]
    with z hz hu hv
  refine ⟨?_,(footprint_iff z).mpr ⟨⟨hz.1.le,hz.2.le⟩,⟨hu.1.le,hu.2.le⟩,⟨hv.1.le,hv.2.le⟩⟩⟩
  change width (still 0) (still S.depth) (z 0) * φ false
    ![z 0,pos (still 0) (z 0) + width (still 0) (still S.depth) (z 0) * z 1,1,z 2] ≠ 0
  rw [hw,still_pos,zero_add]
  exact (mul_pos S.deep (hd.seam _ _ _ hz.1 hz.2 (mul_pos S.deep hu.1)
    (mul_lt_of_lt_one_right S.deep hu.2) hv.1 hv.2)).ne'

end Kasumi.Impact.Film.Second
#print axioms Kasumi.Impact.Film.Second.open_band
#print axioms Kasumi.Impact.Film.Second.amount_pos
#print axioms Kasumi.Impact.Film.Second.component_pos
#print axioms Kasumi.Impact.Film.Second.area_pos
