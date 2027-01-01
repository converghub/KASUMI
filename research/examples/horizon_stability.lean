import horizon_distance
import horizon_transport

noncomputable section
namespace Kasumi.FreeBoundary.Horizon
open Coupled hiding elastic
open Set MeasureTheory Filter Traction
open scoped Topology

variable {m : Motion} {v : Vec → Vec} {b : Body} {t c T a d : ℝ} {W : ℝ × Vec → Vec}

/-- The constant can be chosen on the actual compact trajectories.
The estimate also applies when the discrepancy at the restart time is nonzero. -/
theorem stability {L : ℝ} (h : Evolution m b c T v) (hw : ContDiff ℝ 1 W)
    (hi : Icc a d ⊆ Icc 0 T) (hp : ∀ s ∈ Icc a d, 0 < dilation c s)
    (hl : ∀ s ∈ Icc a d, Laws m b c W s)
    (hb : ∀ s ∈ Icc a d, 4 * |rate c s| ≤ L ∧ ∀ x ∈ b.region, normD W (s,m.pos s x) ≤ L)
    (ht : t ∈ Icc a d) :
    relative m b c W t ≤ Real.exp (L * (t-a)) * relative m b c W a := by
  let g := fun s => Real.exp (-L * (s-a)) * relative m b c W s
  have aux (s) (hs : s ∈ Icc a d) : ∃ z, HasDerivAt g z s ∧ z ≤ 0 := by
    obtain ⟨z,hz,hu⟩ := work_rate h hw (hi hs) (hp s hs) (hl s hs) (hb s hs).2
    have hr := h.regular _ (hi hs)
    have he : z ≤ L * relative m b c W s := by
      have hb₁ : 4 * rate c s ≤ L := by linarith only [(hb s hs).1,le_abs_self (rate c s)]
      have hb₂ : -(3 * rate c s) ≤ L := by
        linarith only [(hb s hs).1,neg_le_abs (rate c s),abs_nonneg (rate c s)]
      rw [split hr hw]
      linarith only [hu,mul_le_mul_of_nonneg_right hb₁
        (Motion.stored_nonneg (m := m) (b := b) (t := s)),
        mul_le_mul_of_nonneg_right hb₂ (hr.volume_nonneg (hp s hs))]
    have hd := (((hasDerivAt_id' s).sub_const a).const_mul (-L)).exp
    refine ⟨_,hd.mul hz,?_⟩
    linarith only [mul_le_mul_of_nonneg_left he (Real.exp_pos (-L * (s-a))).le]
  have hg : AntitoneOn g (Icc a d) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a d)
      (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
    · obtain ⟨_,hv,_⟩ := aux s hs
      exact hv.continuousAt.continuousWithinAt
    · obtain ⟨_,hv,_⟩ := aux s (interior_subset hs)
      exact hv.differentiableAt.differentiableWithinAt
    · obtain ⟨_,hv,he⟩ := aux s (interior_subset hs)
      exact hv.deriv.le.trans he
  have hq := hg (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  simpa only [g,sub_self,mul_zero,Real.exp_zero,inv_one,one_mul,neg_mul,Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _)] using hq

theorem recover_velocity (h : Evolution m b c T v) (hd : Data b c v) (ha : Match m b v a)
    (hw : ContDiff ℝ 1 W) (h₀ : ∀ x ∈ b.region, W (a,m.pos a x) = v x)
    (hi : Icc a d ⊆ Icc 0 T) (hp : ∀ s ∈ Icc a d, 0 < dilation c s)
    (hl : ∀ s ∈ Icc a d, Laws m b c W s) (ht : t ∈ Icc a d) :
    ∀ x ∈ b.region, m.vel t x = W (t,m.pos t x) := by
  have has := left_mem_Icc.mpr (ht.1.trans ht.2)
  have ha' := h.regular a (hi has)
  have hz : relative m b c W a = 0 := by
    have he := (zero_iff ha' hw).mpr (fun x hx => (ha.2 hx).trans (h₀ x hx).symm)
    rw [split ha' hw,he,ha.stored hd ha',ha.volume hd ha' (hp a has),add_zero,add_zero]
  obtain ⟨L,hL⟩ := comparison_bound h hw hp
  have hu := stability h hw hi hp hl hL ht
  have hr := h.regular t (hi ht)
  rw [hz,mul_zero,split hr hw] at hu
  apply (zero_iff hr hw).mp
  have hk : 0 ≤ kineticError m b W t := integral_nonneg fun _ => Motion.sq_pos _
  linarith only [hk,hu,hr.volume_nonneg (hp _ ht),
    Motion.stored_nonneg (m := m) (b := b) (t := t)]

end Kasumi.FreeBoundary.Horizon
end
#print axioms Kasumi.FreeBoundary.Horizon.stability
#print axioms Kasumi.FreeBoundary.Horizon.recover_velocity
