import FanSpinLocal

/-! The two local observables are jointly nonexpansive in normalized vorticity. A dead band around each branch suppresses bounded errors of the second reading entirely. -/
noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord

abbrev Channels := ℝ × ℝ
def gap₁ (v w : Channels) := |v.1-w.1| + |v.2-w.2|
def channels (v : Channels) :=
  (selector v.2*share (max 0 v.1),selector v.2*residual (max 0 v.1))
def sensorError (a : Range) (v w : Channels) :=
  |v.1-w.1| + guard a * |v.2-w.2|

variable {a : Range} {v w : Channels} {x y : ℝ}

theorem selector_range (x : ℝ) : selector x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩

theorem selector_ct : Continuous selector := by
  unfold selector;fun_prop

theorem channels_ct : Continuous channels := by
  have := selector_ct
  unfold channels residual share weightSpin
  fun_prop

theorem gap_nonneg (v w : Channels) : 0 ≤ gap₁ v w :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem gap_symm (v w : Channels) : gap₁ v w=gap₁ w v := by
  unfold gap₁
  rw [abs_sub_comm v.1 w.1,abs_sub_comm v.2 w.2]

theorem gap_tri (v u w : Channels) : gap₁ v w ≤ gap₁ v u+gap₁ u w := by
  unfold gap₁
  linarith only [abs_sub_le v.1 u.1 w.1,abs_sub_le v.2 u.2 w.2]

theorem gap_add (v u w z : Channels) :
    gap₁ (v+u) (w+z) ≤ gap₁ v w+gap₁ u z := by
  simp only [gap₁,Prod.fst_add,Prod.snd_add,add_sub_add_comm]
  linarith only [abs_add_le (v.1-w.1) (u.1-z.1),abs_add_le (v.2-w.2) (u.2-z.2)]

theorem clip_contraction (c : ℝ) :
    |max c x-max c y| ≤ |x-y| := by
  rcases le_total c x with hx|hx <;> rcases le_total c y with hy|hy
  · rw [max_eq_right hx,max_eq_right hy]
  · rw [max_eq_right hx,max_eq_left hy,abs_of_nonneg (sub_nonneg.mpr hx),
      abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]
    linarith only [hy]
  · rw [max_eq_left hx,max_eq_right hy,abs_of_nonpos (sub_nonpos.mpr hy),
      abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]
    linarith only [hx]
  rw [max_eq_left hx,max_eq_left hy,sub_self,abs_zero]
  exact abs_nonneg _

theorem selector_contraction (x y : ℝ) : |selector x-selector y| ≤ |x-y| := by
  have hh : |min 1 (max 0 (|x|-1/2))-min 1 (max 0 (|y|-1/2))| ≤
      |max 0 (|x|-1/2)-max 0 (|y|-1/2)| := by
    simpa only [max_neg_neg,neg_sub_neg,abs_sub_comm] using
      (clip_contraction (x:= -max 0 (|x|-1/2)) (y:= -max 0 (|y|-1/2)) (-1))
  apply hh.trans
  refine (clip_contraction 0).trans ?_
  rw [sub_sub_sub_cancel_right]
  exact abs_abs_sub_abs_le _ _

theorem channels_same (v w : Channels) (h : selector v.2=selector w.2) :
    gap₁ (channels v) (channels w) ≤ |v.1-w.1| := by
  have hu := selector_range w.2
  simp only [gap₁,channels,h,←mul_sub,abs_mul,abs_of_nonneg hu.1]
  rw [←mul_add,share_isometry (le_max_left ..) (le_max_left ..)]
  exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans (clip_contraction 0)

theorem selector_motion (R z t : ℝ) (hr : 0 ≤ R) :
    gap₁ (channels (R,z)) (channels (R,t)) ≤ R*|z-t| := by
  obtain ⟨hu,hv⟩ := share_positive hr
  simp only [gap₁,channels,max_eq_right hr,←sub_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg hv]
  rw [←mul_add,show share R+residual R=R by unfold residual;ring,mul_comm]
  exact mul_le_mul_of_nonneg_left (selector_contraction z t) hr

theorem sensor_lipschitz (hv : Regular a v) (w : Channels) :
    gap₁ (channels w) (channels v) ≤ sensorError a w v := by
  refine (gap_tri _ (channels (v.1,w.2)) _).trans ?_
  exact add_le_add (channels_same _ _ rfl)
    ((selector_motion _ _ _ hv.1.1).trans (mul_le_mul_of_nonneg_right hv.1.2 (abs_nonneg _)))

theorem sensor_deadband (hv : Regular a v) {e : ℝ} (hw : noise v w e) :
    gap₁ (channels w) (channels v) ≤ e :=
  (channels_same _ _ (selector_stable hv hw.2)).trans hw.1

end Kasumi.Fan
#print axioms Kasumi.Fan.selector_range
#print axioms Kasumi.Fan.selector_ct
#print axioms Kasumi.Fan.channels_ct
#print axioms Kasumi.Fan.gap_nonneg
#print axioms Kasumi.Fan.gap_symm
#print axioms Kasumi.Fan.gap_tri
#print axioms Kasumi.Fan.gap_add
#print axioms Kasumi.Fan.clip_contraction
#print axioms Kasumi.Fan.selector_contraction
#print axioms Kasumi.Fan.channels_same
#print axioms Kasumi.Fan.selector_motion
#print axioms Kasumi.Fan.sensor_lipschitz
#print axioms Kasumi.Fan.sensor_deadband
