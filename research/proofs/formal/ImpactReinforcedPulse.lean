import ImpactReinforcedCut

/-! A one-variable, compactly supported correction with prescribed
second derivative at a measured volume. Its value and first derivative
are uniformly as small as requested on the whole real line. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open scoped ContDiff

def centered (a x : ℝ) := (x-a)^2/2
def adjust (a w δ x : ℝ) := w * pulse δ (centered a x)

theorem centered_smooth (a : ℝ) : ContDiff ℝ ∞ (centered a) :=
  ((contDiff_id.sub contDiff_const).pow 2).div_const 2

theorem centered_deriv (a x : ℝ) : HasDerivAt (centered a) (x-a) x := by
  apply (((((hasDerivAt_id' x).sub_const a).pow 2)).div_const 2).congr_deriv
  ring

theorem adjust_smooth (a w δ : ℝ) : ContDiff ℝ ∞ (adjust a w δ) :=
  contDiff_const.mul ((pulse_smooth _).comp (centered_smooth _))

variable {δ R a w x : ℝ}

theorem adjusted_near (a w : ℝ) (hd : 0 < δ) :
    adjust a w δ =ᶠ[𝓝 a] fun t => w * centered a t := by
  have hx : centered a a < δ := by simpa [centered] using hd
  filter_upwards [(centered_smooth a).continuous.continuousAt.eventually
    (gt_mem_nhds hx)] with t ht
  exact congrArg (w * ·) (pulse_inner hd ht.le)

theorem adjusted_off (w : ℝ) (hd : 0 < δ) (hx : 2*δ < centered a x) :
    adjust a w δ =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [(centered_smooth a).continuous.continuousAt.eventually
    (lt_mem_nhds hx)] with t ht
  rw [adjust,pulse_outer hd ht.le,mul_zero]

theorem adjusted_deriv (a w x : ℝ) (hd : 0 < δ) :
    deriv (adjust a w δ) x = w * (deriv cutFunction (centered a x / δ) * (x-a)) := by
  have hp := ((pulse_smooth δ).differentiable (by simp) (centered a x)).hasDerivAt
  rw [pulse_deriv hd] at hp
  exact ((hp.comp x (centered_deriv a x)).const_mul w).deriv

theorem adjusted_bound (a w x : ℝ) (hr : 0 < R) (hu : R ≤ 1)
    {L : ℝ} (hl : 0 < L) (hs : ∀ y ≥ 0, |deriv cutFunction y| ≤ L) :
    let f := adjust a w (R^2/4)
    |f x| + |deriv f x| ≤ (|w|+1)*(1+L)*R := by
  intro f
  have hd : 0 < R^2/4 := by positivity
  rcases le_or_gt (centered a x) (2*(R^2/4)) with hx|hx
  · have hz : 0 ≤ centered a x := by unfold centered; positivity
    have ha : |x-a| ≤ R := by
      unfold centered at hx
      exact (sq_le_sq.mp (by linarith only [hx] : (x-a)^2 ≤ R^2)).trans_eq (abs_of_pos hr)
    have hp := pulse_bound hd hz
    have hp' : |pulse (R^2/4) (centered a x)| ≤ R := by
      rw [abs_of_nonneg hp.1]
      exact hp.2.trans (hx.trans (by nlinarith))
    have hs' := mul_le_mul (hs _ (div_nonneg hz hd.le)) ha (abs_nonneg _) hl.le
    unfold f
    rw [adjusted_deriv _ _ _ hd,adjust,abs_mul,abs_mul w,abs_mul]
    apply (add_le_add (mul_le_mul_of_nonneg_left hp' (abs_nonneg w))
      (mul_le_mul_of_nonneg_left hs' (abs_nonneg w))).trans
    linarith only [mul_nonneg (show 0 ≤ 1+L by positivity) hr.le]
  have he : f =ᶠ[𝓝 x] fun _ => 0 := adjusted_off _ hd hx
  rw [he.eq_of_nhds,he.deriv_eq,deriv_const,abs_zero,zero_add]
  positivity

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.centered_smooth
#print axioms Kasumi.Impact.Atlas.Reinforced.centered_deriv
#print axioms Kasumi.Impact.Atlas.Reinforced.adjust_smooth
#print axioms Kasumi.Impact.Atlas.Reinforced.adjusted_near
#print axioms Kasumi.Impact.Atlas.Reinforced.adjusted_off
#print axioms Kasumi.Impact.Atlas.Reinforced.adjusted_deriv
#print axioms Kasumi.Impact.Atlas.Reinforced.adjusted_bound
