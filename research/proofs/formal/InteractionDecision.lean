import InteractionConditional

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
variable (hi : inImage W s N ε η v)

include hs ha hp he hh hi

theorem numerical_heating :
    (∀ U : Buried.Train a, U.points.length=N → canRead W s P U ξ ε η v →
      0 < observedError P Φ U ξ z H) ↔
    localRadius W s N ε η v H < numerical (certify W s P Φ H N ε η v) := by
  constructor
  · intro h
    have h₀ := radius_nonnegative W s hs hi
    obtain ⟨U,hU,h₁,_,h₂⟩ := every_error W s P ξ z Φ hs ha hp he hh hi
      ((abs_neg _).trans (abs_of_nonneg h₀)).le
    linarith only [h U hU h₁,h₂]
  intro h U hU h₁
  linarith only [h,(abs_le.mp (certified W s P ξ z Φ U hs ha hp hU he hh h₁).signed).1]

theorem numerical_cooling :
    (∀ U : Buried.Train a, U.points.length=N → canRead W s P U ξ ε η v →
      observedError P Φ U ξ z H < 0) ↔
    numerical (certify W s P Φ H N ε η v) < -localRadius W s N ε η v H := by
  constructor
  · intro h
    have h₀ := radius_nonnegative W s hs hi
    obtain ⟨U,hU,h₁,_,h₂⟩ := every_error W s P ξ z Φ hs ha hp he hh hi (abs_of_nonneg h₀).le
    linarith only [h U hU h₁,h₂]
  intro h U hU h₁
  linarith only [h,(abs_le.mp (certified W s P ξ z Φ U hs ha hp hU he hh h₁).signed).2]

theorem zero_possible :
    (∃ U : Buried.Train a, U.points.length=N ∧ canRead W s P U ξ ε η v ∧
      observedError P Φ U ξ z H = 0) ↔
    |numerical (certify W s P Φ H N ε η v)| ≤ localRadius W s N ε η v H := by
  rw [error_range W s P ξ z Φ hs ha hp he hh hi,zero_sub,abs_neg]

theorem least_bound :
    (∀ U : Buried.Train a, U.points.length=N → canRead W s P U ξ ε η v →
      |observedError P Φ U ξ z H| ≤ K) ↔
    |numerical (certify W s P Φ H N ε η v)| + localRadius W s N ε η v H ≤ K := by
  simpa only [localScalar,sub_zero] using
    (exact_scalar W s P ξ z Φ (K:=K) hs ha hp he hh hi 0)

end Kasumi.Interaction
#print axioms Kasumi.Interaction.numerical_heating
#print axioms Kasumi.Interaction.numerical_cooling
#print axioms Kasumi.Interaction.zero_possible
#print axioms Kasumi.Interaction.least_bound
