import FanWall
import FanPulse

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

variable {a : Range} {p t : ℝ} (h : Admits a p)
variable (D B α c r : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I) (m : Kind)
variable (φ : Test4) (R : Rect)
variable {t₀ t₁ : ℝ} (hr : r^2=1) (ht : t₀ ≤ t₁) (hj : Icc t₀ t₁ ⊆ times a)

variable (w : Wall) {f g : ℝ → ℝ}

theorem pulse_parametric (hf : Continuous f) :
    Continuous (fun t => rectI R (fun v => f t*φ.val ((t,lab D c r t (w.pos t)),v))) := by
  have hw := BuriedWeak.wall_cont w
  apply BuriedWeak.across_cont R (f:=fun t v => f t*φ.val ((t,lab D c r t (w.pos t)),v))
  have hc : Continuous (fun q : ℝ × Cross => ((q.1,lab D c r q.1 (w.pos q.1)),q.2)) := by
    unfold lab; fun_prop
  exact (hf.comp continuous_fst).mul ((test_cont φ).comp hc)

theorem pulse_additive (t₀ t₁ : ℝ) (hf : Continuous f) (hg : Continuous g) :
    measurePulse D c r φ R t₀ t₁ w (fun t => f t+g t) =
    measurePulse D c r φ R t₀ t₁ w f + measurePulse D c r φ R t₀ t₁ w g := by
  unfold measurePulse
  rw [←intervalIntegral.integral_add
    ((pulse_parametric D c r φ R w hf).intervalIntegrable _ _)
    ((pulse_parametric D c r φ R w hg).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [add_mul]
  have hp := (test_cont φ).comp
    ((continuous_const (y:=(t,lab D c r t (w.pos t)))).prodMk (continuous_id (X:=Cross)))
  exact across_add R (continuous_const.mul hp) (continuous_const.mul hp)

theorem internal_measure (t₀ t₁ p : ℝ) :
    measurePulse D c r φ R t₀ t₁ w (fun t => pulseRate L i p t .internal) =
    measurePulse D c r φ R t₀ t₁ w (revHeat L i p) + measurePulse D c r φ R t₀ t₁ w (irrHeat i p) := by
  have hf : Continuous (irrHeat i p) := (continuous_const.mul BuriedWeak.continuous_thin).div_const _
  have hg : Continuous (revHeat L i p) :=
    (((continuous_const.mul BuriedWeak.continuous_thin).div_const _).sub continuous_const).sub hf
  exact pulse_additive D c r φ R w t₀ t₁ hg hf

include ht h
theorem entropy_measure (hp : ∀ e, 0 ≤ φ.val e) :
    0 ≤ measurePulse D c r φ R t₀ t₁ w (fun t => pulseRate L i p t .entropy) :=
  intervalIntegral.integral_nonneg ht fun t _ =>
    BuriedWeak.across_nonneg R fun _ _ _ _ => mul_nonneg (entropySheet_pos h i t).le (hp _)

omit h ht in
theorem conserved_measure (hc : BuriedWeak.conservative m) (t₀ t₁ p : ℝ) :
    measurePulse D c r φ R t₀ t₁ w (fun t => pulseRate L i p t m) = 0 := by
  simp [measurePulse,pulse_zero L i m hc,BuriedWeak.across_zero]

end Kasumi.Fan
#print axioms Kasumi.Fan.pulse_parametric
#print axioms Kasumi.Fan.pulse_additive
#print axioms Kasumi.Fan.internal_measure
#print axioms Kasumi.Fan.entropy_measure
#print axioms Kasumi.Fan.conserved_measure
