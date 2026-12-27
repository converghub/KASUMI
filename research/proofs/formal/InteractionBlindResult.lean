import InteractionBlindScan
import InteractionBlindRisk
import InteractionFrontier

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
variable (G : Blind) (s : Instant a) (P : FlowData) (ξ z : ℝ) (Φ : Advance)
variable {H : List ℝ} {N : ℕ} {ε η K : ℝ} (T : Buried.Train a)
    (hs : Schedule a 0 H) (ha : P.α≠0) (hp : Fan.positive (resultT a P.α Φ H))
    (hn : T.points.length=N) (he : 0 ≤ ε) (hh : 0 ≤ η) (hb : ε+η=G.e)
open BuriedFV (Components Within closeSum)
variable (h : (blindSet G s N).Nonempty)

def blindReading (H : List ℝ) (N : ℕ) :=
  hullReport P Φ s H N (boundedScan G s N)
def blindError (H : List ℝ) (N : ℕ) :=
  shockSlope a s H.sum * halfRange (boundedScan G s N)

variable (hN : 0 < N)
include hN

include h in
theorem reading_eq :
    blindReading G s P Φ H N = blindEstimate G s P Φ H N := by
  rw [blindReading,bounded_exact G s hN h,blind_report G s (blind_live G s hN h) hN h]
  rfl

include h in
theorem error_eq :
    blindError G s H N = blindRadius G s H N := by
  rw [blindError,bounded_exact G s hN h,blind_radius G s (blind_live G s hN h) hN h]
  rfl

include ha he hh hb
theorem blind_decision :
    (boundedScan G s N).Nonempty ↔
      ∃ U : Buried.Train a, U.points.length=N ∧ couldRead G s P ξ U ε η := by
  rw [bounded_nonempty G s hN]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨U,hU,h₁,_⟩ := (blind_witness G s P ξ ha he hh hb).mp hu
    exact ⟨U,hU,h₁⟩
  rintro ⟨U,hU,h₁⟩
  exact ⟨_,(some_response G s P U ξ ha hU he hh hb).mpr h₁⟩

include hs hp hn
theorem unknown_exposure {Ω : Type*} [MeasurableSpace Ω] (W : Aperture a Ω)
    (hw : invResponse s W ∈ Icc G.low G.high) (hv : canRead W s P T ξ ε η G.c) :
    let Y := blindReading G s P Φ H N
    let b := blindError G s H N
    WeakSolution P T ξ ∧ Vortical P T ξ ∧ Certificate P ξ z Φ T H Y b ∧
    (boundedScan G s N).Nonempty ∧ (boundedScan G s N).card ≤ 12*N ∧
    (∀ K : ℝ, (∃ E : Components, ∀ U : Buried.Train a, U.points.length=N →
      couldRead G s P ξ U ε η → Certificate P ξ z Φ U H E K) ↔ b ≤ K) ∧
    (∀ K : ℝ, (∀ U : Buried.Train a, U.points.length=N → couldRead G s P ξ U ε η →
      |observedError P Φ U ξ z H| ≤ K) ↔ |numerical Y| + b ≤ K) := by
  have h₁ := all_responses G s P T ξ ha hn he hh hb W hw hv
  have h : (blindSet G s N).Nonempty := ⟨_,h₁⟩
  obtain ⟨hq,hr⟩ := vortical_solution P T ξ ha
  dsimp only
  rw [reading_eq G s P Φ h hN,error_eq G s h hN]
  refine ⟨hq,hr,hull_certificate P Φ s T ξ z hs hn hp (blind_widths G s h) h₁,
    (bounded_nonempty G s hN).mpr h,bounded_count G s N,
    fun _ => full_blind_minimax G s P ξ z Φ hs ha hp he hh hb h,?_⟩
  intro K
  simpa only [blindScalar,sub_zero] using blind_scalar G s P ξ z Φ (K:=K) hs ha hp he hh hb h 0

end Kasumi.Interaction
#print axioms Kasumi.Interaction.reading_eq
#print axioms Kasumi.Interaction.error_eq
#print axioms Kasumi.Interaction.blind_decision
#print axioms Kasumi.Interaction.unknown_exposure
