import medium_ann_cover

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

open Driven

def centerX (u : ℝ) := (xl u+xu u)/2
def centerS (u : ℝ) := (sl u+su u)/2
def centerR (u : ℝ) := 4*centerS u/5

variable {b : ℝ} {R V X : ℝ → ℝ}

set_option maxHeartbeats 1000000 in
theorem uniform_box (hr : RingResolved 2 b R V) (hc : RingChart 2 b R V X) (u : ℝ)
    (hu : u ∈ Icc (0:ℝ) 1) :
    |X u - centerX u| ≤ 16/10^12 ∧ |tailK 2*R (X u)-centerS u| ≤ 64/10^12 := by
  have h₁ : xu u - xl u = 2*(1+u)^4/10^12 := by unfold xl xu; ring
  have h₂ : su u - sl u = 8*(1+u)^4/10^12 := by unfold sl su; ring
  have h₃ := pow_le_pow_left₀ (show 0 ≤ 1+u by linarith [hu.1])
    (show 1+u ≤ (2:ℝ) by linarith [hu.2]) 4
  obtain ⟨hxl,hxu,hsl,hsu⟩ := box_two hr hc u hu
  unfold centerX centerS
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem stagnation_bound {M : ℝ} (hm : 1 < M) (hr : RingTail M b R V)
    {x : ℝ} (hx : x ∈ Icc (front M) b) :
    tailK M * R x + (V x-2*x)^2/2 ≤ tailK M * ratio M + (slip M)^2/2 := by
  let B := fun y => tailK M * R y + (V y-2*y)^2/2
  have d (y : ℝ) (hy : y ∈ Icc (front M) b) :
      HasDerivAt B (-3*(V y-2*y)-2*y) y := by
    obtain ⟨_,_,r,v,hd,hv,_,he⟩ := hr.eqs _ hy
    refine ((hd.const_mul _).add (((hv.sub
      ((hasDerivAt_id' y).const_mul 2)).pow 2).div_const 2)).congr_deriv ?_
    norm_num
    linarith
  have ha : AntitoneOn B (Icc (front M) b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun y hy => (d y hy).continuousAt.continuousWithinAt)
      (fun y hy => (d y (interior_subset hy)).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    have hi := interior_subset hy
    have hf : 0 < front M := div_pos (slip_pos hm) (by norm_num)
    rw [(d y hi).deriv]
    rcases hi.2.eq_or_lt with rfl | ht
    · linarith [hr.wall,hi.1]
    · linarith [hr.forward y ⟨hi.1,ht⟩,hi.1]
  have h := ha (left_mem_Icc.mpr hr.width.le) hx hx.1
  simpa only [B,hr.density,hr.velocity,add_sub_cancel_right] using h

theorem density_box (hr : RingResolved 2 b R V) (hc : RingChart 2 b R V X) (u : ℝ)
    (hu : u ∈ Icc (0:ℝ) 1) :
    |R (X u)-centerR u| ≤ 52/10^12 ∧ |R (X u)+centerR u| ≤ 5 ∧
    V (X u) = 1-u + 2*X u := by
  have hu' : u ∈ Icc 0 (slip 2) := by norm_num [slip,ratio]; exact hu
  have hs := stagnation_bound (by norm_num) hr.toRingTail (hc.inside hu')
  have hp := (hr.eqs _ (hc.inside hu')).2.1
  have hk := abs_le.mp (uniform_box hr hc u hu).2
  have hv := hc.fixed u hu'
  norm_num [coord,slip,tailK,tailP,ratio] at hs hk hv
  refine ⟨?_,?_,by linarith⟩ <;> rw [abs_le] <;> unfold centerR <;>
    constructor <;> linarith [sq_nonneg (V (X u) - 2*X u)]

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.uniform_box
#print axioms Kasumi.FreeBoundary.Medium.Annulus.stagnation_bound
#print axioms Kasumi.FreeBoundary.Medium.Annulus.density_box
