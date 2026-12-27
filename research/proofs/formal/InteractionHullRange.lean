import InteractionHullBound
import InteractionConsistency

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

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω]
variable (W : Aperture a Ω) (s : Instant a) (P : FlowData) (ξ z : ℝ) (Φ : Advance)
variable {H : List ℝ} {N : ℕ} {ε η K : ℝ} {v : Channels} (T : Buried.Train a)
    (hs : Schedule a 0 H) (ha : P.α≠0) (hp : Fan.positive (resultT a P.α Φ H))
    (hn : T.points.length=N) (he : 0 ≤ ε) (hh : 0 ≤ η)
    (hv : canRead W s P T ξ ε η v)
open BuriedFV (Components Within closeSum)
variable (h : consistent W s N ε η v)

include hs ha hp he hh
include hn hv in
theorem certified_hull :
    Certificate P ξ z Φ T H (hullEstimate W s P Φ H N ε η v) (hullRadius W s H N ε η v) := by
  have hi := (support_iff W s P ξ T ha hn he hh).mpr hv
  exact hull_certificate P Φ s T ξ z hs hn hp (support_shape W s ⟨_,hi⟩) hi

theorem extremal_pair {w : Channels} (hw : w ∈ admissiblePairs W s N ε η v) :
    let Y := hullEstimate W s P Φ H N ε η v
    let d := -shockSlope a s H.sum * (together w - midValue (admissiblePairs W s N ε η v) together)
    ∃ U : Buried.Train a, U.points.length=N ∧ canRead W s P U ξ ε η v ∧
      (weakComponents P U ξ z Φ H).space - Y.space = d ∧
      observedError P Φ U ξ z H - numerical Y = d := by
  obtain ⟨U,hU,hv,rfl⟩ := (support_witness W s P ξ ha he hh).mp hw
  have hd := weak_hull_delta P Φ s U ξ z hs hU hp (admissiblePairs W s N ε η v)
  refine ⟨U,hU,hv,hd.space,?_⟩
  rw [←last_three P Φ U ξ z hs hp]
  exact hull_total hd

include h
theorem high_error :
    let Y := hullEstimate W s P Φ H N ε η v
    let d := hullRadius W s H N ε η v
    ∃ U : Buried.Train a, U.points.length=N ∧ canRead W s P U ξ ε η v ∧
      (weakComponents P U ξ z Φ H).space - Y.space = d ∧
      observedError P Φ U ξ z H - numerical Y = d := by
  obtain ⟨w,hw,heq⟩ := (support_shape W s h).sum.low
  have hu := extremal_pair W s P ξ z Φ hs ha hp he hh hw
  have hr : -shockSlope a s H.sum * (together w - midValue (admissiblePairs W s N ε η v) together)
      = hullRadius W s H N ε η v := by
    rw [heq,hullRadius,halfRange,rangeSize,midValue]
    ring
  dsimp only at hu
  rw [hr] at hu
  exact hu

theorem low_error :
    let Y := hullEstimate W s P Φ H N ε η v
    let d := -hullRadius W s H N ε η v
    ∃ U : Buried.Train a, U.points.length=N ∧ canRead W s P U ξ ε η v ∧
      (weakComponents P U ξ z Φ H).space - Y.space = d ∧
      observedError P Φ U ξ z H - numerical Y = d := by
  obtain ⟨w,hw,heq⟩ := (support_shape W s h).sum.high
  have hu := extremal_pair W s P ξ z Φ hs ha hp he hh hw
  have hr : -shockSlope a s H.sum * (together w - midValue (admissiblePairs W s N ε η v) together)
      = -hullRadius W s H N ε η v := by
    rw [heq,hullRadius,halfRange,rangeSize,midValue]
    ring
  dsimp only at hu
  rw [hr] at hu
  exact hu

end Kasumi.Interaction
#print axioms Kasumi.Interaction.certified_hull
#print axioms Kasumi.Interaction.extremal_pair
#print axioms Kasumi.Interaction.high_error
#print axioms Kasumi.Interaction.low_error
