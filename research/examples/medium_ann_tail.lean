import medium_ann_layer

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

open Driven

structure RingTail (M b : ℝ) (R V : ℝ → ℝ) : Prop where
  width : front M < b
  eqs : ∀ r ∈ Icc (front M) b, Layer (tailK M) R V r
  sub : ∀ r ∈ Icc (front M) b, (V r - 2*r)^2 < tailK M * R r
  forward : ∀ r ∈ Ico (front M) b, 2*r < V r
  density : R (front M) = ratio M
  velocity : V (front M) = slip M + 2*front M
  wall : V b = 2*b

structure RingResolved (M b : ℝ) (R V : ℝ → ℝ) : Prop extends RingTail M b R V where
  extent : b ≤ front M + slip M/2
  compress : ∀ r ∈ Icc (front M) b, r*deriv V r + V r ≤ 0
  away : ∀ r ∈ Icc (front M) b,
    tailK M * ratio M - (slip M)^2 ≤ tailK M * R r - (V r - 2*r)^2

theorem resolve {M : ℝ} (hM : 1 < M) : ∃ b R V, RingResolved M b R V := by
  let a := front M
  let w := slip M
  let s := tailK M * ratio M
  have hw := slip_pos hM
  have hk := tailK_pos hM
  have hap : 0 < a := by unfold a front; positivity
  obtain ⟨x,t,hx,ht,hit,hanti⟩ := stop_ring hw (subsonic hM)
  let y := fun r => x (r-a)
  have hi : y a = headAt a w s := by
    simp only [y,sub_self,hx.1]; rfl
  have hr {r : ℝ} (h : r ∈ Icc a (a+t)) : r-a ∈ Icc 0 (w/2) :=
    ⟨sub_nonneg.mpr h.1,by linarith [h.2,show t ≤ w/2 from ht.2]⟩
  have hc {r : ℝ} (h : r ∈ Icc a (a+t)) :
      (y r).1 = r ∧ 0 ≤ (y r).2.1 ∧ y r ∈ strip ∧ HasDerivAt y (driftR (y r)) r := by
    obtain ⟨hg,hd⟩ := hx.2 _ (hr h)
    have hm := (hanti).antitoneOn (hr h) ⟨ht.1.le,ht.2⟩
      (show r-a ≤ t by linarith [h.2])
    change (x t).2.1 ≤ (y r).2.1 at hm
    rw [hit] at hm
    refine ⟨?_,hm,hg.1,?_⟩
    · change (x (r-a)).1 = r
      rw [shared_location (segment hx (hr h).2) (hr h).1]
      change a+(r-a)=r
      ring
    · simpa only [one_smul] using hd.scomp r ((hasDerivAt_id' r).sub_const a)
  refine ⟨a+t,den (tailK M) y,vel y,⟨lt_add_of_pos_right _ ht.1,?_,?_,?_,?_,?_,?_⟩,
    add_le_add_left ht.2 a,?_,?_⟩
  · intro r h
    obtain ⟨he,hu,hm,hd⟩ := hc h
    refine profile_at (hap.trans_le h.1) hk he hu hm.1.ne' ?_ hd
    have hgap := hm.1
    rw [gap,ahead,max_eq_left hu] at hgap
    nlinarith
  · intro r h
    have he := hc h
    rw [vel,add_sub_cancel_right,sound hk he.2.1]
    exact lt_add_of_pos_left _ he.2.2.1.1
  · intro r h
    have hu := hanti (hr (Ico_subset_Icc_self h)) ⟨ht.1.le,ht.2⟩
      (show r-a < t by linarith [h.2])
    change (x t).2.1 < (y r).2.1 at hu
    rw [hit] at hu
    exact lt_add_of_pos_left _ hu
  · change den (tailK M) y a = _
    rw [den,hi]
    simp [headAt,s,hk.ne']
  · change vel y a = _
    rw [vel,hi]; rfl
  · simp only [vel,y,add_sub_cancel_left,hit,zero_add]
  · intro r h
    obtain ⟨he,hu,hm,hd⟩ := hc h
    have hp := hap.trans_le h.1
    have hg := hm.1
    have hf := falls hm
    have hn : 0 ≤ (y r).2.1^2/gap (y r) * ((y r).2.1/r+2) := by positivity
    have hdv : deriv (vel y) r + ((y r).2.1/r+2) ≤ 0 := by
      rw [(rate_velocity hd).deriv]
      simp only [driftR,spread,he,ahead,max_eq_left hu]
      linarith
    have hi := mul_nonpos_of_nonneg_of_nonpos hp.le hdv
    rw [mul_add,mul_add,mul_div_cancel₀ _ hp.ne'] at hi
    unfold vel at *
    linarith
  · intro r h
    rw [vel,add_sub_cancel_right,sound hk (hc h).2.1,add_sub_cancel_right]
    exact (shared_safety (segment hx (hr h).2) (hr h)).1

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.resolve
