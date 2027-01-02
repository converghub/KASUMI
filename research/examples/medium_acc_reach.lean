import medium_acc_bound

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Driven
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

variable {w s r t : ℝ} {x : ℝ → Jet}

theorem continuation (hw : 0 < w) (hs : w^2 < s) : ∃ x, Run w s (w/2) x := by
  refine continue_path (by positivity) strip_open (fun _ h => regular_rhs h.1.ne')
    (head_strip hw hs) ?_
  intro b hb y hi hy
  have cut (r : ℝ) (hr : r ∈ Ico 0 b) : Run w s r y :=
    ⟨hi,fun u hu => hy u ⟨hu.1,hu.2.trans_lt hr.2⟩⟩
  obtain ⟨z,hz⟩ := deriv_limit hb.1 (d := fun t => rhs (y t))
    (fun t ht => ⟨(hy t ht).2,
      bounded_speed hw hs (cut t ht) ⟨ht.1,ht.2.le.trans hb.2⟩⟩)
  have he : ∀ᶠ t in 𝓝[<] b, s-w^2 ≤ gap (y t) ∧ 2*(s-w^2) ≤ margin (y t) := by
    filter_upwards [Ico_mem_nhdsLT hb.1] with t ht
    exact safety (cut t ht) ⟨ht.1,ht.2.le.trans hb.2⟩
  have hg : s-w^2 ≤ gap z :=
    ge_of_tendsto (gap_cont.continuousAt.tendsto.comp hz) (he.mono (fun _ h => h.1))
  have hm : 2*(s-w^2) ≤ margin z :=
    ge_of_tendsto (margin_cont.continuousAt.tendsto.comp hz) (he.mono (fun _ h => h.2))
  exact ⟨z,⟨by linarith,by linarith⟩,hz⟩

theorem descending (hx : Run w s t x) :
    StrictAntiOn (fun r => (x r).2.1) (Icc 0 t) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 t)
    (fun r hr => (hx.2 r hr).2.continuousAt.snd.fst.continuousWithinAt) ?_
  intro r hr
  have hh := hx.2 r (interior_subset hr)
  rw [(first_rate (second_rate hh.2)).deriv]
  exact (falls hh.1).trans (by norm_num)

structure Contact (w s t : ℝ) (x : ℝ → Jet) : Prop where
  run : Run w s (w/2) x
  time : t ∈ Ioc 0 (w/2)
  hit : (x t).2.1 = 0

theorem contact (hw : 0 < w) (hs : w^2 < s) : ∃ x t, Contact w s t x := by
  obtain ⟨x,hx⟩ := continuation hw hs
  have hn : 0 ≤ w/2 := by positivity
  have he : (x (w/2)).2.1 ≤ 0 := by
    have hp := (le_max_left _ _).trans (approach hx (right_mem_Icc.mpr hn))
    linarith
  have hi : (x 0).2.1 = w := by rw [hx.1]; rfl
  have hc : ContinuousOn (fun u => (x u).2.1) (Icc 0 (w/2)) :=
    fun _ hu => (hx.2 _ hu).2.continuousAt.snd.fst.continuousWithinAt
  obtain ⟨t,ht,heq⟩ := intermediate_value_Icc' hn hc (show (0:ℝ) ∈ Icc _ _ from
    ⟨he,by rw [hi]; exact hw.le⟩)
  change (x t).2.1 = 0 at heq
  have ht' : 0 < t := ht.1.lt_of_ne (by intro e; rw [← e,hi] at heq; exact hw.ne' heq)
  exact ⟨x,t,hx,⟨ht',ht.2⟩,heq⟩

theorem contact_unique {y : ℝ → Jet} (hx : Contact w s t x) (hy : Contact w s r y) :
    t = r ∧ EqOn x y (Icc 0 (w/2)) := by
  have he := path_unique (fun z h => regular_rhs (x:=z) h.1.ne') hx.run hy.run
  have hu : r ∈ Icc 0 (w/2) := ⟨hy.time.1.le,hy.time.2⟩
  refine ⟨(descending hx.run).injOn ⟨hx.time.1.le,hx.time.2⟩ hu ?_,he⟩
  simp only [hx.hit, he hu,hy.hit]

end Kasumi.FreeBoundary.Medium.Driven
end
#print axioms Kasumi.FreeBoundary.Medium.Driven.continuation
#print axioms Kasumi.FreeBoundary.Medium.Driven.descending
#print axioms Kasumi.FreeBoundary.Medium.Driven.contact
#print axioms Kasumi.FreeBoundary.Medium.Driven.contact_unique
