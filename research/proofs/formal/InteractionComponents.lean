import InteractionLedger
import FanFeedback
import FanJoint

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
variable (P : FlowData) (T : Buried.Train a) (ξ z : ℝ)
variable {H : List ℝ} (hs : Schedule a 0 H)

/-! The first three entries integrate densities and surface measures against
the same global weak solution. The last three use the declared Fan discretization. -/
def byPolicy (σ : Policy) (H : List ℝ) : Components where
  compression := observedWork P T ξ H.sum
  shock := observedShock P T ξ H.sum
  friction := observedDrag P T ξ H.sum
  space := spatialError P.D P.B z P.α P.L P.hL T H.sum
  time := temporalError P.D P.B z P.α P.L P.hL T H
  iterate := iterationError P.D P.B z P.α P.L P.hL T σ H

def weakComponents (Φ : Advance) (H : List ℝ) : Components :=
  { byPolicy P T ξ z implicitRule H with
    iterate := trialGain P.D P.B z P.α P.L P.hL T Φ H -
      computed P.D P.B z P.α P.L P.hL T implicitRule H }

include hs
theorem policy_eq (σ : Policy) : byPolicy P T ξ z σ H =
    Fan.actual P.D P.B z P.α P.L P.hL T σ H := by
  have ht := end_time hs
  rw [byPolicy,work_identity P T ξ z ht,observedShock,shock_identity P T ξ z ht.1,
    observedDrag,drag_identity P T ξ z ht,Fan.actual]

theorem terms_eq (Φ : Advance) : weakComponents P T ξ z Φ H =
    physicalTotal P.D P.B z P.α P.L P.hL T Φ H := by
  rw [weakComponents,policy_eq P T ξ z hs,physicalTotal]

theorem scheme_closed (σ : Policy) :
    closeSum (byPolicy P T ξ z σ H) = computed P.D P.B z P.α P.L P.hL T σ H := by
  rw [policy_eq P T ξ z hs]
  exact exact_sum _ _ _ _ _ _ T σ hs

theorem trial_closed (Φ : Advance) (hp : Fan.positive (resultT a P.α Φ H)) :
    closeSum (weakComponents P T ξ z Φ H)=trialGain P.D P.B z P.α P.L P.hL T Φ H ∧
    (weakComponents P T ξ z Φ H).iterate=T.points.length*signedError a P.α Φ H ∧
    |(weakComponents P T ξ z Φ H).iterate| ≤
      T.points.length*(16*BuriedFV.density a*monitoredBound a P.α Φ H) ∧
    ∀ i, |resultT a P.α Φ H i-finalT a P.α implicitRule H i| ≤ monitoredBound a P.α Φ H := by
  rw [terms_eq P T ξ z hs]
  obtain ⟨h₁,h₂,h₃⟩ := feedback_sum P.D P.B z P.α P.L P.hL Φ hs T hp
  exact ⟨h₁,h₂,h₃,monitored_phase _ _ hs⟩

end Kasumi.Interaction
#print axioms Kasumi.Interaction.policy_eq
#print axioms Kasumi.Interaction.terms_eq
#print axioms Kasumi.Interaction.scheme_closed
#print axioms Kasumi.Interaction.trial_closed
