import InteractionTrain
import InteractionSheet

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

variable (P : FlowData) (i : I) (m : Kind) (φ : Test4) (B : Rect) (T : Buried.Train a)
    (ξ t₀ t₁ : ℝ)
variable (a : Range) (p c r : ℝ)

theorem continuousPairPulse :
    Continuous (fun u => pairMass P i m (restrict φ u) a p c t₀ t₁) :=
  (continuousPulse P i m φ t₀ t₁ a p c 1).add (continuousPulse P i m φ t₀ t₁ a p c (-1))

theorem averagePairPulse :
    BuriedWeak.across B (fun u => pairMass P i m (restrict φ u) a p c t₀ t₁) =
      pairTrack P φ B t₀ t₁ (fun p t => atom P.L i p t m) a p c := by
  unfold pairMass pairTrack
  rw [across_add B (continuousPulse P i m φ t₀ t₁ a p c 1)
      (continuousPulse P i m φ t₀ t₁ a p c (-1)),averagePulse,averagePulse]

theorem pulses_continuous :
    Continuous fun u => trainPulse P i m (restrict φ u) T ξ t₀ t₁ :=
  continuous_finset_sum _ fun _ _ => continuousPairPulse P i m φ t₀ t₁ _ _ _

theorem average_pulses :
    BuriedWeak.across B (fun u => trainPulse P i m (restrict φ u) T ξ t₀ t₁) =
      pulses P i m φ B T ξ t₀ t₁ := by
  unfold trainPulse pulses singular
  rw [across_sum B Finset.univ
    (f:=fun k : Index T => fun u => pairMass P i m (restrict φ u) _ (T.points.get k)
      (site ξ k.val) t₀ t₁)
    (fun k _ => continuousPairPulse P i m φ t₀ t₁ _ _ _)]
  exact Finset.sum_congr rfl fun k _ => averagePairPulse P i m φ B t₀ t₁ _ _ _

end Kasumi.Interaction
#print axioms Kasumi.Interaction.continuousPairPulse
#print axioms Kasumi.Interaction.averagePairPulse
#print axioms Kasumi.Interaction.pulses_continuous
#print axioms Kasumi.Interaction.average_pulses
