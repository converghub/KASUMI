import MomentFinite

/-! Pull the pressure interval away from its left endpoint before constructing an extension. -/
noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1)

theorem pull_diff (q : ℝ) (a : Range) (x y : ℝ) :
    pull a q y-pull a q x=(1-q)*(y-x) := by unfold pull; ring

theorem pull_regular (a : Range) (q x : ℝ) :
    HasDerivAt (pull a q) (1-q) x := by
  simpa only [mul_one] using (((hasDerivAt_id' x).const_mul (1-q)).add_const (q*a.hi))

include hq
theorem pull_smooth (h : Smooth a N D) : Smooth a N (compress a D q) := by
  constructor
  · intro i hi
    have hc : Continuous (pull a q) := continuous_iff_continuousAt.mpr
      fun x => (pull_regular a q x).continuousAt
    exact continuousOn_const.mul ((h.cont i hi).comp hc.continuousOn (fun _ hx => pulls hq hx))
  intro i hi x hx
  have hd := ((h.der i hi _ (pull_inside hq hx)).comp x (pull_regular a q x)).const_mul
    ((1-q)^i)
  unfold compress
  convert hd using 1
  simp only [pow_succ]
  ring

theorem pull_profile (hs : Profile a N D) : Profile a N (compress a D q) := by
  have hh := sub_pos.mpr hq.2
  refine ⟨pull_smooth hq hs.toSmooth,?_,?_⟩
  · intro x hx y hy hxy
    have hu : pull a q x ≤ pull a q y := sub_nonneg.mp
      (by rw [pull_diff]; exact mul_nonneg hh.le (sub_nonneg.mpr hxy))
    exact mul_le_mul_of_nonneg_left (hs.anti (pulls hq hx) (pulls hq hy) hu) (by positivity)
  intro x y z hl hi hj hu
  have hv := hs.bent _ _ _ (pulls hq (a:=a) (x:=x) ⟨hl,(hi.trans hj).le.trans hu⟩).1
    (pull_less hq a hi) (pull_less hq a hj) (pulls hq ⟨hl.trans (hi.trans hj).le,hu⟩).2
  rw [pull_diff,pull_diff,pull_diff] at hv
  unfold compress
  apply le_of_mul_le_mul_left _ hh
  linarith only [mul_le_mul_of_nonneg_left hv (show 0≤(1-q)^(N-1) by positivity)]

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.pull_diff
#print axioms Kasumi.Buried.Moment.pull_regular
#print axioms Kasumi.Buried.Moment.pull_smooth
#print axioms Kasumi.Buried.Moment.pull_profile
