import InteractionInstrument
import InteractionDecision
import InteractionGlobalRisk
import InteractionScan
import InteractionAllMach
import InteractionAdvance
import InteractionRecovered
import InteractionFilmRisk
import InteractionDisjoint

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
variable (hN : 0 < N)

include hs ha hp hn hN he hh hv in
theorem three_phase_result :
    let Y := scannedEstimate W s P Φ H N ε η v
    let b := scannedRadius W s H N ε η v
    WeakSolution P T ξ ∧ Vortical P T ξ ∧
    observedGain P T ξ H.sum =
      observedWork P T ξ H.sum + observedShock P T ξ H.sum + observedDrag P T ξ H.sum ∧
    Certificate P ξ z Φ T H Y b ∧
    b ≤ localRadius W s N ε η v H ∧ localRadius W s N ε η v H ≤ threshold W H N ε η ∧
    (∀ K : ℝ, (∃ E : Components, ∀ U : Buried.Train a, U.points.length=N →
      canRead W s P U ξ ε η v → Certificate P ξ z Φ U H E K) ↔ b ≤ K) ∧
    (∀ K : ℝ, (∀ U : Buried.Train a, U.points.length=N → canRead W s P U ξ ε η v →
      |observedError P Φ U ξ z H| ≤ K) ↔ |numerical Y|+b ≤ K) := by
  obtain ⟨hw,hr⟩ := vortical_solution P T ξ ha
  have hc := (scan_nonempty W s P ξ ha he hh hN).mpr (show
    ∃ U : Buried.Train a, U.points.length=N ∧ canRead W s P U ξ ε η v from ⟨T,hn,hv⟩)
  have hi := (scan_decision W s hN).mp hc
  exact ⟨hw,hr,observed_law P T ξ (end_time hs),
    scan_certificate W s P ξ z Φ T hs ha hp hn he hh hv hN,
    (scan_radius W s hi hN).trans_le (computable_cap W s hs hi),
    full_cap W s N ε η v hs,fun _ => scan_minimax W s P ξ z Φ hs ha hp he hh hN hc,
    fun _ => scan_sharp W s P ξ z Φ hs ha hp he hh hN hc⟩

include hs ha hn hN he hh hv in
theorem policy_result (σ : Policy) :
    WeakSolution P T ξ ∧ Vortical P T ξ ∧
    Certificate P ξ z (policyAdvance a σ) T H
      (scannedEstimate W s P (policyAdvance a σ) H N ε η v) (scannedRadius W s H N ε η v) ∧
    (0 < H.sum → observedError P (policyAdvance a σ) T ξ z H < -16*H.sum*N) := by
  obtain ⟨hw,hr,_,hc,_⟩ := three_phase_result W s P ξ z (policyAdvance a σ) T hs ha
    (policy_positive P hs σ) hn he hh hv hN
  refine ⟨hw,hr,hc,?_⟩
  subst N
  exact policy_cooled P T ξ z hs σ hN

include hs ha hp hn hN hh in
theorem field_certificate (m e : Ω → ℝ → Readout)
    (h : Calibrated W s P ξ m e T N) (h₁ : gap₁ v (acquired W s P ξ m N) ≤ η) :
    let b := bill W P ξ m e N
    WeakSolution P T ξ ∧ Vortical P T ξ ∧
    Certificate P ξ z Φ T H (scannedEstimate W s P Φ H N b η v) (scannedRadius W s H N b η v) := by
  obtain ⟨hw,hr,_,hc,_⟩ := three_phase_result W s P ξ z Φ T hs ha hp hn
    (bill_nonnegative W s P ξ m e T hn ha h) hh
    (received W s P ξ m e T hn ha h v h₁) hN
  exact ⟨hw,hr,hc⟩

end Kasumi.Interaction
#print axioms Kasumi.Interaction.three_phase_result
#print axioms Kasumi.Interaction.policy_result
#print axioms Kasumi.Interaction.field_certificate
