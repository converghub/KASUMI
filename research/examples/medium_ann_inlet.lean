import medium_ann_layer

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

open Driven

def ringIn : Set Jet := upstreamSide ∩ {z | 0 < z.1}

theorem backward {x : Jet} (hx : x ∈ ringIn) : NearLip (fun y => -driftR y) x := by
  simpa only [zero_sub] using (NearLip.const (0:Jet)).sub (drift_lip hx.1.2.2.ne hx.2)

theorem clock_back {x : ℝ → Jet} {a M T : ℝ}
    (hx : Path (fun y => -driftR y) ringIn (headAt a M 1) T x)
    {u : ℝ} (hu : u ∈ Icc 0 T) : (x u).1 = a-u := by
  have he := trace_affine (f := fun r => (x r).1) (c := -1) hu
    (fun r hr => first_rate (hx.2 r hr).2)
  simpa only [hx.1,headAt,mul_neg,mul_one,sub_eq_add_neg] using he

structure RingInlet (M a c : ℝ) (R V : ℝ → ℝ) : Prop where
  start : c < a
  bulk : ∀ r ∈ Icc c a, Layer 1 R V r
  supersonic : ∀ r ∈ Icc c a, R r < (V r-2*r)^2
  density : R a = 1
  velocity : V a = M+2*a

theorem inlet {M : ℝ} (hM : 1 < M) {a : ℝ} (hp : 0 < a) : ∃ c R V, RingInlet M a c R V := by
  have hm := one_pos.trans hM
  have hi : headAt a M 1 ∈ ringIn := by
    refine ⟨?_,hp⟩
    simp only [upstreamSide,headAt,mem_setOf_eq,gap,ahead,max_eq_left hm.le]
    exact ⟨hm,by linarith,by nlinarith⟩
  obtain ⟨T,hT,x,hx⟩ := local_path (ahead_open.inter (isOpen_lt continuous_const continuous_fst)) (fun _ h => backward h) hi
  let y := fun u => x (a-u)
  have he : y a = headAt a M 1 := by simp only [y,sub_self,hx.1]
  have ha {r : ℝ} (hr : r ∈ Icc (a-T) a) : a-r ∈ Icc 0 T :=
    ⟨sub_nonneg.mpr hr.2,by linarith [hr.1]⟩
  refine ⟨a-T,den 1 y,vel y,by linarith,?_,?_,?_,?_⟩
  · intro r hr
    obtain ⟨hg,hd⟩ := hx.2 _ (ha hr)
    have hc : (y r).1 = r := by
      show (x (a-r)).1 = r
      rw [clock_back hx (ha hr), sub_sub_cancel]
    refine profile_at (show 0 < r by rw [← hc]; exact hg.2) one_pos hc hg.1.1.le hg.1.2.2.ne hg.1.2.1 ?_
    simpa only [neg_smul,one_smul,neg_neg] using hd.scomp r ((hasDerivAt_id' r).const_sub a)
  · intro r hr
    have hg : y r ∈ upstreamSide := (hx.2 _ (ha hr)).1.1
    have hh := sound one_pos hg.1.le
    rw [vel,add_sub_cancel_right]
    linarith [hg.2.2]
  · simp [den,he,headAt]
  · rw [vel,he]; rfl

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.backward
#print axioms Kasumi.FreeBoundary.Medium.Annulus.clock_back
#print axioms Kasumi.FreeBoundary.Medium.Annulus.inlet
