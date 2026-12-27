import InteractionComponents

noncomputable section
namespace Kasumi.Interaction
open Set
open Fan
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
open BuriedWeak
attribute [local simp] SlipShock.final_coord

open Buried (inward wave Material Train)
open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable {a : Range} {p t x : ℝ} {w : Fan.Field}

open BuriedFV (Components Within closeSum)
open Buried (worstRadius effective)
variable (P : FlowData) (T : Buried.Train a) (ξ z : ℝ)
variable (σ : Policy) {H : List ℝ} (hs : Schedule a 0 H) {n N : ℕ} {u ε : ℝ}

theorem sampled_power (hu : u ∈ times a) (n : ℕ) :
    signal P T ξ z u (pressureGauge u 0 (·^n)) = scan P.D P.B z P.α T u n :=
  sample_equals P T ξ z _ (power_regular u 0 n) hu

include hs
theorem snapshot_recovers (s : Instant a) (hn : 1 ≤ T.points.length) (hN : T.points.length ≤ n) :
    restore z P.α P.L σ H s (record P T ξ n)
      (reconstruct z H.sum s (record P T ξ n)) = byPolicy P T ξ z σ H := by
  rw [record_eq,policy_eq P T ξ z hs]
  exact recovered _ _ _ _ _ _ T σ hs s hn hN

variable (ha : a.lo < a.hi) (hN : 2 ≤ N)
include ha hN

theorem history_minimax (K : ℝ) :
    (∃ E : History a (N-1) → Components, ∀ T : Buried.Train a, T.points.length=N →
      Within K (byPolicy P T ξ z σ H) (E (record P T ξ (N-1)))) ↔
      worstRadius a N H.sum ≤ K := by
  simp only [fun T => policy_eq P T ξ z hs,record_eq]
  exact joint_minimax _ _ _ _ _ _ σ hs ha hN K

theorem history_minimax_noise (hu : u ∈ times a) (he : 0 ≤ ε) (K : ℝ) :
    (∃ E : History a (N-1) → ℝ → Components, ∀ T : Buried.Train a, T.points.length=N →
      ∀ y : ℝ, |signal P T ξ z u (pressureGauge u 0 (·^N))-y| ≤ ε →
        Within K (byPolicy P T ξ z σ H) (E (record P T ξ (N-1)) y)) ↔
      worstRadius (effective a u N ε hu.1 he) N H.sum ≤ K := by
  simp only [fun T => policy_eq P T ξ z hs,record_eq,fun T => sampled_power P T ξ z hu]
  exact joint_minimax_noise _ _ _ _ _ _ σ hs ha hN hu.1 he K

end Kasumi.Interaction
#print axioms Kasumi.Interaction.sampled_power
#print axioms Kasumi.Interaction.snapshot_recovers
#print axioms Kasumi.Interaction.history_minimax
#print axioms Kasumi.Interaction.history_minimax_noise
