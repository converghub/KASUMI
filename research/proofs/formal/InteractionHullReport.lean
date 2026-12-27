import InteractionBoxCenter
import InteractionCertified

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

def compensate (g d : ℝ) (X : Components) : Components :=
  { X with friction := X.friction-g*d, space := X.space+g*d }

def hullReport (H : List ℝ) (N : ℕ) (S : Set Channels) :=
  compensate (shockSlope a s H.sum) (misalignment S) (baseline P Φ s H N (midChannels S))

theorem exact_compensation (g d : ℝ) (X : Components) : closeSum (compensate g d X) = closeSum X := by
  simp only [closeSum,compensate]
  ring

include hs hn hp in
theorem hull_closure (S : Set Channels) :
    closeSum (hullReport P Φ s H N S) = trialGain P.D P.B z P.α P.L P.hL T Φ H := by
  rw [hullReport,exact_compensation,baseline_close P Φ s T z hs hn hp]

structure HullDeltas (g c : ℝ) (S : Set Channels) (v : Channels) (X Y : Components) : Prop where
  work : X.compression-Y.compression =
    -c*(v.1-(midChannels S).1)+(g-c)*(v.2-(midChannels S).2)
  shock : X.shock-Y.shock = g*(v.1-(midChannels S).1)
  friction : X.friction-Y.friction =
    c*(together v-midValue S together)+(g-c)*misalignment S
  space : X.space-Y.space = -g*(together v-midValue S together)
  time : X.time = Y.time
  iterate : X.iterate = Y.iterate

theorem hull_delta (H : List ℝ) (N : ℕ) (S : Set Channels) (v : Channels) :
    HullDeltas (shockSlope a s H.sum) (dragSlope a s H.sum) S v
      (baseline P Φ s H N v) (hullReport P Φ s H N S) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := estimate_delta P.α P.L implicitRule a N s H v (midChannels S)
  refine ⟨h₁,?_,?_,?_,h₅,rfl⟩ <;> simp only [hullReport,compensate,baseline,misalignment,together]
  · linear_combination h₂
  · linear_combination h₃
  linear_combination h₄

include hs hn hp in
theorem weak_hull_delta (S : Set Channels) :
    HullDeltas (shockSlope a s H.sum) (dragSlope a s H.sum) S (expected T s)
      (weakComponents P T ξ z Φ H) (hullReport P Φ s H N S) := by
  rw [←baseline_eq P Φ s T ξ z hs hn hp]
  exact hull_delta ..

theorem hull_total {g c : ℝ} {S : Set Channels} {v : Channels} {X Y : Components}
    (h : HullDeltas g c S v X Y) :
    numerical X-numerical Y = -g*(together v-midValue S together) := by
  rw [numerical,numerical,h.time,h.iterate,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
  exact h.space

end Kasumi.Interaction
#print axioms Kasumi.Interaction.exact_compensation
#print axioms Kasumi.Interaction.hull_closure
#print axioms Kasumi.Interaction.hull_delta
#print axioms Kasumi.Interaction.weak_hull_delta
#print axioms Kasumi.Interaction.hull_total
