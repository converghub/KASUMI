import InteractionInversion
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
variable (P : FlowData) (Φ : Advance) {H : List ℝ} {N : ℕ} (s : Instant a)
    (T : Buried.Train a) (ξ z : ℝ) (hs : Schedule a 0 H) (hn : T.points.length=N)
    (hp : Fan.positive (resultT a P.α Φ H))

def baseline (H : List ℝ) (N : ℕ) (v : Channels) : Components :=
  { estimate a P.α P.L implicitRule H N s v with iterate := N*signedError a P.α Φ H }

def numerical (Y : Components) := Y.space+Y.time+Y.iterate
def physicalPart (Y : Components) := Y.compression+Y.shock+Y.friction
def observedError (H : List ℝ) :=
  trialGain P.D P.B z P.α P.L P.hL T Φ H - observedGain P T ξ H.sum

theorem decomposed (Y : Components) : physicalPart Y + numerical Y = closeSum Y := by
  rw [physicalPart,numerical,closeSum]
  ring

include hs
theorem first_three :
    physicalPart (weakComponents P T ξ z Φ H) = observedGain P T ξ H.sum :=
  (observed_law P T ξ (end_time hs)).symm

include hp
theorem last_three :
    numerical (weakComponents P T ξ z Φ H) = observedError P Φ T ξ z H := by
  rw [observedError,←(trial_closed P T ξ z hs Φ hp).1,←decomposed,
    first_three P Φ T ξ z hs,add_sub_cancel_left]

include hn
theorem baseline_eq :
    baseline P Φ s H N (expected T s) = weakComponents P T ξ z Φ H := by
  subst N
  rw [baseline,estimate_expected P.D P.B z P.α P.L P.hL T implicitRule hs s.property.1,
    terms_eq P T ξ z hs]
  rw [←(feedback_sum P.D P.B z P.α P.L P.hL Φ hs T hp).2.1]
  rfl

theorem baseline_close (v : Channels) :
    closeSum (baseline P Φ s H N v) = trialGain P.D P.B z P.α P.L P.hL T Φ H := by
  subst N
  have hh := sensor_closure P.D P.B z P.α P.L P.hL T implicitRule hs (u:=s) v
  have hm := monitor_energy P.D P.B z P.α P.L P.hL Φ hs T hp
  have hz : (estimate a P.α P.L implicitRule H T.points.length s v).iterate = 0 := by
    simp only [estimate,complete,Fan.assemble,sub_self,mul_zero]
  rw [baseline,closeSum]
  rw [closeSum,hz] at hh
  dsimp only
  linear_combination hh-hm

end Kasumi.Interaction
#print axioms Kasumi.Interaction.decomposed
#print axioms Kasumi.Interaction.first_three
#print axioms Kasumi.Interaction.last_three
#print axioms Kasumi.Interaction.baseline_eq
#print axioms Kasumi.Interaction.baseline_close
