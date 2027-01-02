import medium_ann_flow

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

open Driven

variable {w s t : ℝ} {x : ℝ → Jet}

def Track (w s t : ℝ) (x : ℝ → Jet) :=
  Path driftR ringDomain (headAt (w/8) w s) t x

theorem segment (hx : Track w s t x) {r : ℝ} (hr : r ≤ t) : Descent w s r x := by
  refine ⟨hx.1,fun u hu => ?_⟩
  obtain ⟨hm,hd⟩ := hx.2 u ⟨hu.1,hu.2.trans hr⟩
  exact ⟨hm.1,first_rate hd,⟨_,first_rate (second_rate hd),(radial_fall hm).le⟩,
    second_rate (second_rate hd)⟩

theorem drift_bound (hw : 0 < w) (hs : w^2 < s) (hx : Descent w s t x)
    (ht : t ∈ Icc 0 (w/2)) :
    ‖driftR (x t)‖ ≤ 4 + w^2/(s-w^2) + 5*w + (1+w^2/(s-w^2))*10 := by
  have hd := shared_bounded_speed hw hs hx ht
  have ha := shared_location hx ht.1
  have h0 : 0 ≤ ahead (x t) := le_max_right _ _
  have hm : ahead (x t) ≤ w := by linarith [shared_approach hx ht,ht.1]
  have hp : 0 < (x t).1 := by linarith [ht.1]
  have hg := (shared_safety hx ht).1
  have hc : 0 < s-w^2 := by linarith
  have hn := hc.trans_le hg
  have hu : spread (x t) ≤ (1+w^2/(s-w^2))*10 := by
    apply mul_le_mul
    · exact add_le_add_left (div_le_div₀ (sq_nonneg w) (pow_le_pow_left₀ h0 hm 2) hc hg) _
    · have h : ahead (x t)/(x t).1 ≤ 8 := (div_le_iff₀ hp).mpr (by linarith [ht.1])
      linarith
    · positivity
    · positivity
  have hm' : 0 ≤ spread (x t) := by unfold spread; positivity
  have hs' : ‖((0,-spread (x t),0) : Jet)‖ = spread (x t) := by
    simp [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg hm',hm']
  have he : driftR (x t) = rhs (x t) + ((0,-spread (x t),0) : Jet) := by
    simp [driftR, rhs, sub_eq_add_neg]
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add hd (hs'.le.trans hu))

theorem extend_ring (hw : 0 < w) (hs : w^2 < s) : ∃ x, Track w s (w/2) x := by
  have ho : IsOpen ringDomain := strip_open.inter (isOpen_lt continuous_const continuous_fst)
  refine continue_path (by positivity) ho (fun _ h => drift_lip h.1.1.ne' h.2)
    ⟨head_strip hw hs,show 0 < w/8 by positivity⟩ ?_
  intro b hb y hi hy
  have cut (r : ℝ) (hr : r ∈ Ico 0 b) : Descent w s r y :=
    segment (t:=r) ⟨hi,fun u hu => hy u ⟨hu.1,hu.2.trans_lt hr.2⟩⟩ le_rfl
  obtain ⟨z,hz⟩ := deriv_limit hb.1 (d := fun t => driftR (y t))
    (fun t ht => ⟨(hy t ht).2,drift_bound hw hs (cut t ht) ⟨ht.1,ht.2.le.trans hb.2⟩⟩)
  have he : ∀ᶠ t in 𝓝[<] b, s-w^2 ≤ gap (y t) ∧ 2*(s-w^2) ≤ margin (y t) ∧
      w/8 ≤ (y t).1 := by
    filter_upwards [Ico_mem_nhdsLT hb.1] with t ht
    have h := shared_safety (cut t ht) ⟨ht.1,ht.2.le.trans hb.2⟩
    exact ⟨h.1,h.2,by rw [shared_location (cut t ht) ht.1]; exact le_add_of_nonneg_right ht.1⟩
  have hg : s-w^2 ≤ gap z :=
    ge_of_tendsto (gap_cont.continuousAt.tendsto.comp hz) (he.mono (fun _ h => h.1))
  have hm : 2*(s-w^2) ≤ margin z :=
    ge_of_tendsto (margin_cont.continuousAt.tendsto.comp hz) (he.mono (fun _ h => h.2.1))
  have hr : w/8 ≤ z.1 := ge_of_tendsto (continuous_fst.continuousAt.tendsto.comp hz) (he.mono (fun _ h => h.2.2))
  exact ⟨z,⟨⟨by linarith,by linarith⟩,by linarith⟩,hz⟩

theorem stop_ring (hw : 0 < w) (hs : w^2 < s) :
    ∃ x t, Track w s (w/2) x ∧ t ∈ Ioc 0 (w/2) ∧ (x t).2.1 = 0 ∧
      StrictAntiOn (fun u => (x u).2.1) (Icc 0 (w/2)) := by
  obtain ⟨x,hx⟩ := extend_ring hw hs
  have hn : 0 ≤ w/2 := by positivity
  have he : (x (w/2)).2.1 ≤ 0 := by
    have hp := (le_max_left _ _).trans
      (shared_approach (segment hx le_rfl) (right_mem_Icc.mpr hn))
    linarith
  have hi : (x 0).2.1 = w := by rw [hx.1]; rfl
  have hc : ContinuousOn (fun u => (x u).2.1) (Icc 0 (w/2)) :=
    fun _ hu => (hx.2 _ hu).2.continuousAt.snd.fst.continuousWithinAt
  obtain ⟨t,ht,heq⟩ := intermediate_value_Icc' hn hc (show (0:ℝ) ∈ Icc _ _ from
    ⟨he,by rw [hi]; exact hw.le⟩)
  change (x t).2.1 = 0 at heq
  have ht' : 0 < t := ht.1.lt_of_ne (by intro e; rw [← e,hi] at heq; exact hw.ne' heq)
  refine ⟨x,t,hx,⟨ht',ht.2⟩,heq,strictAntiOn_of_deriv_neg (convex_Icc _ _) hc ?_⟩
  intro r hr
  have hh := hx.2 r (interior_subset hr)
  rw [(first_rate (second_rate hh.2)).deriv]
  exact (radial_fall hh.1).trans (by norm_num)

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.segment
#print axioms Kasumi.FreeBoundary.Medium.Annulus.drift_bound
#print axioms Kasumi.FreeBoundary.Medium.Annulus.extend_ring
#print axioms Kasumi.FreeBoundary.Medium.Annulus.stop_ring
