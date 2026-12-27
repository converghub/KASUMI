import FanCurrent

/-! Smooth extensions outside the physical layers. All derivatives at both edges remain the physical ones. -/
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

open BuriedWeak (Test4 Event Cross Rect Wall τ ex ey ez partialAt test_cont derivative_cont
  twoD lab weak_strip across_sub across_add across_interval across_moving across_eq
  ray yAxis zAxis stream Kind times fixed shock contact movingEdge)
open EulerRay (Axis)
open StiffPhase (EOS)
local notation "rectI" => BuriedWeak.across

open Filter Topology
def threshold (x : ℝ) := x + BuriedWeak.ramp (1/2-x)
def safeThin (t : ℝ) := (threshold (span t))⁻¹
def safeLog (x : ℝ) := log (threshold x)
def safeRoot (x : ℝ) := √(threshold (4*x)/4)

theorem threshold_pos (x : ℝ) : 0 < threshold x := by
  rcases lt_or_ge 0 x with h|h
  · exact add_pos_of_pos_of_nonneg h (BuriedWeak.ramp_nonneg _)
  rw [threshold,BuriedWeak.ramp_closed,max_eq_right (by linarith : 0 ≤ 1/2-x)]
  nlinarith only [sq_nonneg x]

theorem threshold_eq {x : ℝ} (h : 1/2 < x) : threshold x=x := by
  rw [threshold,BuriedWeak.ramp_zero (by linarith : 1/2-x ≤ 0),add_zero]

theorem threshold_C1 : ContDiff ℝ 1 threshold :=
  contDiff_id.add (BuriedWeak.ramp_C1.comp (contDiff_const.sub contDiff_id))

theorem safeThin_C1 : ContDiff ℝ 1 safeThin :=
  (threshold_C1.comp (contDiff_const.add contDiff_id)).inv (fun _ => (threshold_pos _).ne')

theorem safeLog_C1 : ContDiff ℝ 1 safeLog :=
  threshold_C1.log (fun _ => (threshold_pos _).ne')

theorem safeRoot_C1 : ContDiff ℝ 1 safeRoot :=
  ((threshold_C1.comp (contDiff_const.mul contDiff_id)).div_const _).sqrt
    (fun _ => (div_pos (threshold_pos _) (by norm_num : (0:ℝ)<4)).ne')

theorem safeThin_pos (t : ℝ) : 0 < safeThin t := inv_pos.mpr (threshold_pos _)

theorem safeThin_eq {t : ℝ} (h : 1/2 < span t) : safeThin t=thin t := by
  rw [safeThin,threshold_eq h,thin,max_eq_right (show 1/2 ≤ 1+t from h.le)]; rfl

theorem safeRoot_eq {x : ℝ} (h : 1/8 < x) : safeRoot x=√x := by
  rw [safeRoot,threshold_eq (by linarith : 1/2 < 4*x),mul_div_cancel_left₀ _ (by norm_num : (4:ℝ)≠0)]

theorem span_near {q : Event} (h : 0 ≤ q.1.1) :
    ∀ᶠ e : Event in 𝓝 q, 1/2 < span e.1.1 :=
  (show Continuous (fun e : Event => span e.1.1) by unfold span; fun_prop).continuousAt.eventually (lt_mem_nhds (show 1/2 < span q.1.1 by unfold span; linarith))

end Kasumi.Fan
#print axioms Kasumi.Fan.threshold_pos
#print axioms Kasumi.Fan.threshold_eq
#print axioms Kasumi.Fan.threshold_C1
#print axioms Kasumi.Fan.safeThin_C1
#print axioms Kasumi.Fan.safeLog_C1
#print axioms Kasumi.Fan.safeRoot_C1
#print axioms Kasumi.Fan.safeThin_pos
#print axioms Kasumi.Fan.safeThin_eq
#print axioms Kasumi.Fan.safeRoot_eq
#print axioms Kasumi.Fan.span_near
