import BuriedWeakGate
import BuriedWeakWeight

/-! A single-side test is fixed by the range and the observation geometry. Its definition does not use the individual pressures. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)

variable (D c r : ℝ) (B : Rect) (t₀ t₁ : ℝ)

def cutoff (a : Range) (x : ℝ) :=
  stepUp (window a) x * stepUp (1/4) (1/2-x)

theorem cutoff_C1 (a : Range) : ContDiff ℝ 1 (cutoff a) :=
  (step_C1 (window_pos a)).mul ((step_C1 (by norm_num : (0:ℝ) < 1/4)).comp
    (contDiff_const.sub contDiff_id))

theorem cutoff_nonneg (a : Range) (x : ℝ) : 0 ≤ cutoff a x :=
  mul_nonneg (step_nonnegative _ _) (step_nonnegative _ _)

theorem cutoff_off (a : Range) {x : ℝ} (hx : x ≤ 0 ∨ 1/2 ≤ x) : cutoff a x = 0 := by
  rcases hx with h|h
  · rw [cutoff,step_left _ h,zero_mul]
  rw [cutoff,step_left _ (sub_nonpos.mpr h),mul_zero]

theorem cutoff_on {a : Range} {x : ℝ} (hx : window a ≤ x) (h : x ≤ 1/4) :
    cutoff a x = 1 := by
  rw [cutoff,step_right (window_pos a) hx,
    step_right (by norm_num : (0:ℝ)<1/4) (show 1/4 ≤ 1/2-x by linarith),one_mul]

def oneFace (a : Range) : Test4 where
  val q := shape B t₀ t₁ q.1.1 q.2 * cutoff a (r*(q.1.2-(c+D*q.1.1)))
  smooth := (shape_C1 B t₀ t₁).mul ((cutoff_C1 a).comp
    (contDiff_const.mul ((contDiff_snd.comp contDiff_fst).sub
      (contDiff_const.add (contDiff_const.mul (contDiff_fst.comp contDiff_fst))))))

theorem narrow (h : Admits a p) (ht : t ∈ times a) :
    window a ≤ core a p t ∧ core a p t ≤ 1/4 := by
  have hs : (1:ℝ)/2 < speed p := by
    rw [fast (strong h)]
    exact lt_add_of_pos_right _ (div_pos (by norm_num) (sub_pos.mpr (strong h)))
  have hw := window_pos a
  have h₁ : window a ≤ lag a t := by unfold lag; linarith only [ht.1]
  have h₂ : lag a t ≤ window a+window a/2 := by unfold lag; linarith only [ht.2]
  rw [core]
  constructor
  · have he := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*speed p by linarith)
    nlinarith only [hw,he,hs]
  have hh := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*speed p by linarith)
  have hu := (extent h).2
  unfold core lag at hu
  linarith

theorem exact_plateau (h : Admits a p) (ht : t ∈ times a) (hr : r^2=1) (u : Cross) :
    (oneFace D c r B t₀ t₁ a).val ((t,lab D c r t (core a p t)),u) =
      shape B t₀ t₁ t u := by
  simp only [oneFace,lab,add_sub_cancel_left,←mul_assoc,←sq,hr,one_mul,
    cutoff_on (narrow h ht).1 (narrow h ht).2,mul_one]

theorem opposite_plateau (h : Admits a p) (ht : t ∈ times a) (hr : r^2=1) (u : Cross) :
    (oneFace D c r B t₀ t₁ a).val ((t,lab D c (-r) t (core a p t)),u) = 0 := by
  have h₁ : r*(-r*core a p t) ≤ 0 := by
    rw [neg_mul,mul_neg,←mul_assoc,←sq,hr,one_mul]
    exact neg_nonpos.mpr ((window_pos a).le.trans (narrow h ht).1)
  simp only [oneFace,lab,add_sub_cancel_left,cutoff_off a (.inl h₁),mul_zero]

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.cutoff_C1
#print axioms Kasumi.BuriedWeak.cutoff_nonneg
#print axioms Kasumi.BuriedWeak.cutoff_off
#print axioms Kasumi.BuriedWeak.cutoff_on
#print axioms Kasumi.BuriedWeak.narrow
#print axioms Kasumi.BuriedWeak.exact_plateau
#print axioms Kasumi.BuriedWeak.opposite_plateau
