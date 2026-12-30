import ImpactCoarseDeparture

/-! The same solution can give either sign of the caloric projection
error. Both meshes are fixed in time. Only their spatial partitions
differ. This says nothing about the sign of the separate evolution
discrepancy of an arbitrary numerical method. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Wedge Film MeasureTheory Finset

variable (d : Setup) {S : Stack} (w : Window S)

theorem quiet_band (hl : w.left < launch w) (hr : launch w < trailing w) :
    let D := compressionFront S.gas
    ∃ H l r : ℝ, 0 < H ∧ w.left ≤ l ∧ r ≤ 0 ∧ r ≤ trailing w ∧
      launch w-l = leftOpt D H ∧ r-launch w = rightOpt D H ∧
      ∀ y ∈ Set.Icc l r, |tailSignal w y - tailSignal w (launch w)| ≤
        Real.sqrt (peak D / S.gas.post.ρ) := by
  intro D
  have hp : 0 < peak D := (incident_units S.gas).2.2
  have he := Real.sqrt_pos_of_pos (div_pos hp S.gas.post.density)
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp ((tail_continuous w).continuousAt
    (x := launch w)) _ he
  obtain ⟨H,hh,hs⟩ := exists_between (lt_min hδ (lt_min (sub_pos.mpr hl)
    (lt_min (neg_pos.mpr (launch_neg w)) (sub_pos.mpr hr))))
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hs
  obtain ⟨hc,hf⟩ := lt_min_iff.mp hb
  obtain ⟨hg,hi⟩ := lt_min_iff.mp hf
  obtain ⟨hu,hv,hw,_⟩ := optimal_split D H hh
  refine ⟨H,launch w - leftOpt D H,launch w + rightOpt D H,hh,
    by linarith only [hc,hv,hw],by linarith only [hg,hu,hw],by linarith only [hi,hu,hw],
    sub_sub_cancel _ _,add_sub_cancel_left _ _,?_⟩
  intro y hy
  have hq : dist y (launch w) < δ := by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith only [hy.1,hy.2,hu,hv,hw,ha]
  exact (Real.dist_eq _ _).symm.le.trans (hd hq).le

theorem negative_mesh (h : S.Oriented) (hl : w.left < launch w) (hr : launch w < trailing w) :
    ∃ v ∈ attainable d w, v < 0 := by
  let D := compressionFront S.gas
  obtain ⟨H,l,r,hh,ha,hb,hq,he,hf,hv⟩ := quiet_band w hl hr
  obtain ⟨_,_,hs,_⟩ := optimal_split D H hh
  have hw : r-l = H := by unfold D at hs; linarith only [he,hf,hs]
  have hd := hb.trans (S.deep.trans w.right_gt).le
  have hp : 0 < peak D := (incident_units S.gas).2.2
  have hρ := S.gas.post.density
  have hm (j : Stream) :
      hidden (streams d w w.finish j) (slab l r) < hidden (streams d w w.start j) (slab l r) := by
    have hu := terminal_quiet d w j.1 j.2 h ha hd
      (sub_nonneg.mp (le_trans hh.le hw.symm.le)) hq _ hv
    have low := initial_peak d w j.1 j.2 h hh ha hb he hf
    apply lt_of_le_of_lt hu
    apply lt_of_lt_of_le _ low
    rw [hw,Real.sq_sqrt (div_pos hp hρ).le,mul_right_comm,mul_div_cancel₀ _ hρ.ne']
    exact half_lt_self (mul_pos hp hh)
  have hn : localShift d w (slab l r) < 0 :=
    sub_neg.mpr (sum_lt_sum_of_nonempty univ_nonempty (fun j _ => hm j))
  obtain ⟨v,hn,hv⟩ := mem_closure_iff.mp (local_attainable d w h ha hd)
    (Set.Iio 0) isOpen_Iio hn
  exact ⟨v,hv,hn⟩

def separated := w.left < launch w ∧ launch w < trailing w ∧ solidTip S w.finish < w.right

theorem two_signs (h : S.Oriented) (hp : separated w) :
    (∃ v ∈ attainable d w, v < 0) ∧ (∃ v ∈ attainable d w, 0 < v) :=
  ⟨negative_mesh d w h hp.1 hp.2.1,positive_mesh d w h hp.2.2⟩

theorem separate_window (S : Stack) (t : ℝ) :
    ∃ w : Window S, w.start < t ∧ w.finish = S.back ∧ separated w := by
  let a := min (min t 0) (S.gas.rear S.liquid.load * S.back / S.gas.s) - 1
  have ha : a < min t 0 := (sub_lt_self _ zero_lt_one).trans_le (min_le_left _ _)
  have hb : a < S.gas.rear S.liquid.load * S.back / S.gas.s :=
    (sub_lt_self _ zero_lt_one).trans_le (min_le_right _ _)
  have hc := (lt_div_iff₀ S.gas.speed_pos).mp hb
  let u := enclosure S (lt_min_iff.mp ha).2 S.delay (.inl le_rfl) 1 zero_le_one
  refine ⟨u,(lt_min_iff.mp ha).1,rfl,?_,?_,?_⟩
  · exact (sub_lt_self _ zero_lt_one).trans_le (min_le_left _ _)
  · rw [mul_comm] at hc
    exact hc
  exact lt_add_one _

theorem always_ambiguous (S : Stack) (h : S.Oriented) (t : ℝ) :
    ∃ w : Window S, w.start < t ∧ w.finish = S.back ∧
      (∃ v ∈ attainable d w, v < 0) ∧ (∃ v ∈ attainable d w, 0 < v) := by
  obtain ⟨u,ha,hb,hc⟩ := separate_window S t
  exact ⟨u,ha,hb,two_signs d u h hc⟩

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.quiet_band
#print axioms Kasumi.Impact.Coarse.negative_mesh
#print axioms Kasumi.Impact.Coarse.two_signs
#print axioms Kasumi.Impact.Coarse.separate_window
#print axioms Kasumi.Impact.Coarse.always_ambiguous
