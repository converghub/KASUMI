import InteractionRisk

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
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω]
variable (W : Aperture a Ω) (s : Instant a) (P : FlowData) (ξ z : ℝ)
    (Φ : Advance) {H : List ℝ} {N : ℕ} {ε η K : ℝ}
variable (hs : Schedule a 0 H) (ha : P.α≠0) (hp : Fan.positive (resultT a P.α Φ H))
  (hn : 0 < N) (he : 0 ≤ ε) (hh : 0 ≤ η)

variable (T : Buried.Train a) (v : Channels)
    {Ξ : Type*} [MeasurableSpace Ξ] (U : Aperture a Ξ)

include ha he hh

theorem observed_ball :
    canRead W s P T ξ ε η v ↔
      gap₁ v (4*exposure W*Buried.testSum T.points rate,
        4*exposure W*Buried.testSum T.points partner) ≤ ε+η := by
  rw [combined_iff W s P T ξ 0 ha,possible_iff _ he hh,←combine_profile,
    ←expose_eq W s P T ξ 0 ha,noiseless W s P T ξ ha]

theorem shape_equivalent (s' : Instant a) (ξ' : ℝ) (hU : exposure W = exposure U)
    {ε' η' : ℝ} (he' : 0 ≤ ε') (hh' : 0 ≤ η') (hb : ε+η=ε'+η') :
    canRead W s P T ξ ε η v ↔ canRead U s' P T ξ' ε' η' v := by
  rw [observed_ball W s P ξ ha he hh,observed_ball U s' P ξ' ha he' hh',hU,hb]

omit ha he hh in
def maskedRisk (H : List ℝ) (N : ℕ) (b K : ℝ) (E : Channels → Components) :=
  ∀ U : Aperture a Ω, exposure W = exposure U → ∀ s' : Instant a, ∀ ξ' ε' η',
    0 ≤ ε' → 0 ≤ η' → ε'+η'=b → combinedRisk U s' P ξ' z Φ H N ε' η' K E

theorem masks_equivalent (H : List ℝ) (N : ℕ) (E : Channels → Components) :
    maskedRisk W P z Φ H N (ε+η) K E ↔ combinedRisk W s P ξ z Φ H N ε η K E := by
  constructor
  · exact fun h => h W rfl s ξ ε η he hh rfl
  intro h U hU s' ξ' ε' η' he' hh' hb T hT v hv
  exact h T hT v ((shape_equivalent W s P ξ ha he hh T v U s' ξ' hU he' hh' hb.symm).mpr hv)

include hs hp hn in
theorem masked_minimax :
    (∃ E, maskedRisk W P z Φ H N (ε+η) K E) ↔ threshold W H N ε η ≤ K := by
  let s₀ : Instant a := ⟨0,le_rfl,(window_pos a).le⟩
  rw [←weighted_minimax W s₀ P 0 z Φ hs ha hp hn he hh]
  exact exists_congr fun E => masks_equivalent W s₀ P 0 z Φ ha he hh H N E

end Kasumi.Interaction
#print axioms Kasumi.Interaction.observed_ball
#print axioms Kasumi.Interaction.shape_equivalent
#print axioms Kasumi.Interaction.masks_equivalent
#print axioms Kasumi.Interaction.masked_minimax
