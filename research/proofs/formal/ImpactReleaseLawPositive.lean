import ImpactReleaseLawSources
import ImpactSecondTraces

/-! Strict positivity for a common smooth detecting pair. An open
set before the collision already witnesses every bulk mechanism.
No positivity of viscosity inside the fan is assumed. -/
noncomputable section
namespace Kasumi.Impact.Film.Release.Second
open Coupled Wedge MeasureTheory Filter Topology Set
open Kasumi.Impact.Film.Second (Detects open_band fronts_pos)

variable (d : Setup) {S : Stack} (w : Window S) (b : Bool) (c : Fin 4)
  (φ : Bool → Scalar)

theorem inside_box {z : X} (hi : w.inside z) : z ∈ w.box := by
  obtain ⟨ht,he,hl,hr,ha,hb,hu,hv⟩ := hi
  rw [Window.box,region,Set.mem_setOf_eq,still_pos,still_pos]
  exact ⟨⟨ht.le,he.le⟩,⟨hl.le,hr.le⟩,⟨ha.le,hb.le⟩,⟨hu.le,hv.le⟩⟩

variable (ho : S.Oriented) (hn : Expanding S) (ht : d.start ≤ w.start)
include ho hn ht

theorem amount_pos (hp : ContDiff ℝ 1 (φ b)) (hφ : ∀ z, 0 ≤ φ b z) (hd : Detects w φ) :
    0 < amount d w b c (φ b) := by
  obtain ⟨l,r,hl,hr,h,ha⟩ := open_band d w b c ho ht
  obtain ⟨t,ht₁,ht₂⟩ := exists_between w.early
  obtain ⟨x,hx₁,hx₂⟩ := exists_between h
  let p : X := ![t,x,1/2,1/2]
  have hq : (1 : ℝ)/2 ∈ Ioo (0 : ℝ) 1 := by norm_num
  have inside (k : Slot) {u v : ℝ} (h : p k ∈ Ioo u v) :
      ∀ᶠ z : X in 𝓝 p, z k ∈ Ioo u v :=
    (continuous_apply k).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds h)
  apply (integral_pos_iff_support_of_nonneg_ae (term_ae d w b c ho hn ht hφ)
    (term_integrable d w b c ho hn ht hp)).mpr
  rw [Measure.restrict_apply' (show MeasurableSet w.box by rw [w.box_eq]; exact measurableSet_Icc)]
  apply Measure.measure_pos_of_mem_nhds MeasureTheory.volume (x := p)
  filter_upwards [inside 0 (u := w.start) (v := 0) ⟨ht₁,ht₂⟩,
    inside 1 (u := l) (v := r) ⟨hx₁,hx₂⟩,inside 2 hq,inside 3 hq] with z hz hx hy hv
  have hi : w.inside z := ⟨hz.1,hz.2.trans (S.time_pos.trans w.late),
    hl.trans_lt hx.1,hx.2.trans_le hr,hy.1,hy.2,hv⟩
  have hf : ¬inFan S z := fun h => not_le.mpr (hz.2.trans S.time_pos) h.1.le
  have hu : 0 < term d b S c z := by
    rw [term,if_neg hf]
    exact ha z hz hx hy
  exact ⟨(mul_pos (hd.interior b z hi) hu).ne',inside_box w hi⟩

theorem component_pos (hp : ∀ j, ContDiff ℝ 1 (φ j)) (hφ : ∀ j z, 0 ≤ φ j z)
    (hd : Detects w φ) : 0 < component d w c φ :=
  mul_pos zero_lt_two (add_pos (amount_pos d w false c φ ho hn ht (hp false) (hφ false) hd)
    (amount_pos d w true c φ ho hn ht (hp true) (hφ true) hd))

theorem positive (hp : ∀ j, ContDiff ℝ 1 (φ j)) (hc : Joined φ)
    (hφ : ∀ j z, 0 ≤ φ j z) (hd : Detects w φ) : ∀ k, 0 < entries d w φ k := by
  have h (j : Bool) := fronts_pos w j φ (hp j).continuous (hφ j) hd
  have g (i : Bool) := interface_pos d w i φ ho hn hp hc hφ hd
  have e (c : Fin 4) := component_pos d w c φ ho hn ht hp hφ hd
  intro k
  fin_cases k
  · exact mul_pos zero_lt_two (add_pos (h false) (h true))
  · exact e 0
  · exact e 1
  · exact e 3
  · exact add_pos (g false) (g true)
  exact e 2

end Kasumi.Impact.Film.Release.Second
#print axioms Kasumi.Impact.Film.Release.Second.inside_box
#print axioms Kasumi.Impact.Film.Release.Second.amount_pos
#print axioms Kasumi.Impact.Film.Release.Second.component_pos
#print axioms Kasumi.Impact.Film.Release.Second.positive
