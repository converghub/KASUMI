import InteractionAperture
import FanVerified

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

def threshold (H : List ℝ) (N : ℕ) (ε η : ℝ) :=
  min (H.sum*(ε+η)/exposure W) (2*H.sum*N*(a.hi-a.lo))

def report (H : List ℝ) (N : ℕ) (ε η : ℝ) (v : Channels) :=
  monitoredEstimate a P.α P.L Φ H N s ((ε+η)/mass (response W s)) (reducePair (response W s) v)

def combinedRisk (H : List ℝ) (N : ℕ) (ε η K : ℝ) (E : Channels → Components) : Prop :=
  ∀ T : Buried.Train a, T.points.length=N → ∀ v, canRead W s P T ξ ε η v →
    Within K (physicalTotal P.D P.B z P.α P.L P.hL T Φ H) (E v)

def profileRisk (H : List ℝ) (N : ℕ) (ε K : ℝ) (E : (Ω → Channels) → Components) : Prop :=
  ∀ T : Buried.Train a, T.points.length=N → ∀ f, rawFits W s P T ξ ε f →
    Within K (physicalTotal P.D P.B z P.α P.L P.hL T Φ H) (E f)

theorem read_independent (s' : Instant a) (T : Buried.Train a) (v : Channels) :
    canRead W s P T ξ ε η v ↔ canRead W s' P T ξ ε η v := Iff.rfl

include hs

theorem threshold_eq (N : ℕ) (ε η : ℝ) :
    threshold W H N ε η = risk a N s H.sum ((ε+η)/mass (response W s)) := by
  rw [radius_value a N s.property.1 (end_time hs).1,threshold,response_mass,shockSlope]
  congr 1
  have hm := exposure_pos W
  have ht := Buried.lag_pos a s.property.1
  field_simp
  ring

include ha hp he
include hh in
theorem optimal_report (N : ℕ) :
    combinedRisk W s P ξ z Φ H N ε η (threshold W H N ε η) (report W s P Φ H N ε η) := by
  intro T hT v hv
  rw [threshold_eq W s hs]
  exact monitored_upper P.D P.B z P.α P.L P.hL Φ hs s.property ha hp _ _ T hT _
    ((normalized W s P T ξ z ha he hh).mp hv)

include hn

include hh in
theorem weighted_minimax :
    (∃ E, combinedRisk W s P ξ z Φ H N ε η K E) ↔ threshold W H N ε η ≤ K := by
  constructor
  · rintro ⟨E,hE⟩
    rw [threshold_eq W s hs]
    apply monitored_lower P.D P.B z P.α P.L P.hL Φ hs s.property ha hn
      (div_nonneg (add_nonneg he hh) (positive_mass (response W s)).le)
      (E:=fun v => E (mass (response W s) • v))
    intro T hT v hv
    apply hE T hT
    rw [normalized W s P T ξ z ha he hh,recover_pair]
    exact hv
  intro h
  exact ⟨report W s P Φ H N ε η,fun T hT v hv =>
    looser (optimal_report W s P ξ z Φ hs ha hp he hh N T hT v hv) h⟩

theorem full_profile_minimax :
    (∃ E, profileRisk W s P ξ z Φ H N ε K E) ↔ threshold W H N ε 0 ≤ K := by
  constructor
  · rintro ⟨E,hE⟩
    rw [threshold_eq W s hs,add_zero]
    apply monitored_lower P.D P.B z P.α P.L P.hL Φ hs s.property ha hn
      (div_nonneg he (positive_mass (response W s)).le) (E:=fun v => E (profile (response W s) v))
    intro T hT v hv
    apply hE T hT
    rw [raw_iff W s P T ξ z ha]
    exact reproduce_fit _ hv
  intro h
  obtain ⟨E,hE⟩ := (weighted_minimax W s P ξ z Φ hs ha hp hn he le_rfl).mpr h
  refine ⟨fun f => E (combine (response W s) f),fun T hT f hf => ?_⟩
  exact hE T hT _ ⟨f,hf,by simp [gap₁]⟩

end Kasumi.Interaction
#print axioms Kasumi.Interaction.read_independent
#print axioms Kasumi.Interaction.threshold_eq
#print axioms Kasumi.Interaction.optimal_report
#print axioms Kasumi.Interaction.weighted_minimax
#print axioms Kasumi.Interaction.full_profile_minimax
