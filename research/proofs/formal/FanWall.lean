import FanModel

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

def measurePulse (D c r : ℝ) (φ : Test4) (R : Rect) (t₀ t₁ : ℝ) (w : Wall) (b : ℝ → ℝ) :=
  ∫ t in t₀..t₁, rectI R (fun v => b t * φ.val ((t,lab D c r t (w.pos t)),v))

theorem crossing_difference (Q J : Current) (w : Wall) (b : ℝ → ℝ)
    (ht : t₀ ≤ t₁) (he : ∀ t ∈ Icc t₀ t₁, ∀ v,
      traceX D c r φ Q w v t - traceX D c r φ J w v t =
        b t*φ.val ((t,lab D c r t (w.pos t)),v)) :
    crossing D c r φ R Q t₀ t₁ w - crossing D c r φ R J t₀ t₁ w =
      measurePulse D c r φ R t₀ t₁ w b := by
  have hc (P : Current) : Continuous (fun t => rectI R (fun v => traceX D c r φ P w v t)) :=
    BuriedWeak.across_cont R (f:=fun t v => traceX D c r φ P w v t)
      ((traceX_cont D c r φ P w).comp (continuous_snd.prodMk continuous_fst))
  unfold crossing measurePulse
  rw [←intervalIntegral.integral_sub ((hc Q).intervalIntegrable _ _) ((hc J).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro t ht'
  have hd (P : Current) : Continuous (fun v => traceX D c r φ P w v t) :=
    (traceX_cont D c r φ P w).comp (continuous_id.prodMk continuous_const)
  exact (across_sub R (hd Q) (hd J)).symm.trans (across_eq R (he t ht'))

include ht
theorem same_boundary (Q J : FluxEval) (w : Wall)
    (he : ∀ t ∈ Icc t₀ t₁, ∀ v, rateNormal r Q w t v = rateNormal r J w t v) :
    boundaryX D c r φ R Q t₀ t₁ w = boundaryX D c r φ R J t₀ t₁ w := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro t ht'
  apply across_eq
  intro v
  rw [he t ht']

variable {Q J : Current} {U W : FluxEval} {w : Wall}
    (hQ : ∀ t ∈ Icc t₀ t₁, ∀ v, Models Q U ((t,r*w.pos t),v))
    (hJ : ∀ t ∈ Icc t₀ t₁, ∀ v, Models J W ((t,r*w.pos t),v))
include hQ
theorem boundary_model :
    boundaryX D c r φ R U t₀ t₁ w = crossing D c r φ R Q t₀ t₁ w := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro t ht'
  apply across_eq
  intro v
  rw [rateNormal,(hQ t ht' v).front,(hQ t ht' v).time]
  rfl

include hJ
theorem wall_measure (b : ℝ → ℝ)
    (he : ∀ t ∈ Icc t₀ t₁, ∀ v, rateNormal r U w t v - rateNormal r W w t v = b t) :
    boundaryX D c r φ R U t₀ t₁ w - boundaryX D c r φ R W t₀ t₁ w =
      measurePulse D c r φ R t₀ t₁ w b := by
  rw [boundary_model D c r φ R ht hQ,boundary_model D c r φ R ht hJ]
  apply crossing_difference _ _ _ _ _ _ _ _ _ ht
  intro t ht' v
  have hh := he t ht' v
  rw [rateNormal,rateNormal,(hQ t ht' v).front,(hQ t ht' v).time,(hJ t ht' v).front,
    (hJ t ht' v).time] at hh
  rw [traceX,traceX,←sub_mul,hh]

end Kasumi.Fan
#print axioms Kasumi.Fan.crossing_difference
#print axioms Kasumi.Fan.same_boundary
#print axioms Kasumi.Fan.boundary_model
#print axioms Kasumi.Fan.wall_measure
