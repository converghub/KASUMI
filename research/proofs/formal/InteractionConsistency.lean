import InteractionHullReport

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

def admissiblePairs (N : ℕ) (ε η : ℝ) (v : Channels) :=
  supported s N (reducePair (response W s) v) ((ε+η)/mass (response W s))

def hullRadius (H : List ℝ) (N : ℕ) (ε η : ℝ) (v : Channels) :=
  shockSlope a s H.sum * halfRange (admissiblePairs W s N ε η v)

def hullEstimate (H : List ℝ) (N : ℕ) (ε η : ℝ) (v : Channels) :=
  hullReport P Φ s H N (admissiblePairs W s N ε η v)

def consistent (N : ℕ) (ε η : ℝ) (v : Channels) :=
  (admissiblePairs W s N ε η v).Nonempty

theorem support_shape (h : consistent W s N ε η v) :
    OrderedWidths (admissiblePairs W s N ε η v) := directional_widths s h

include ha he hh

include hn in
theorem support_iff :
    expected T s ∈ admissiblePairs W s N ε η v ↔ canRead W s P T ξ ε η v := by
  rw [normalized W s P T ξ 0 ha he hh,signals_exact s.property _ _ _ _ ha]
  exact and_iff_right ((train_image s N).mpr ⟨T,hn,rfl⟩)

theorem support_witness {u : Channels} :
    u ∈ admissiblePairs W s N ε η v ↔
    ∃ U : Buried.Train a, U.points.length=N ∧ canRead W s P U ξ ε η v ∧ expected U s=u := by
  constructor
  · intro hu
    obtain ⟨U,hU,rfl⟩ := (train_image s N).mp hu.1
    exact ⟨U,hU,(support_iff W s P ξ U ha hU he hh).mp hu,rfl⟩
  rintro ⟨U,hU,hv,rfl⟩
  exact (support_iff W s P ξ U ha hU he hh).mpr hv

theorem consistency_iff :
    consistent W s N ε η v ↔
      ∃ U : Buried.Train a, U.points.length=N ∧ canRead W s P U ξ ε η v := by
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨U,hU,hv,_⟩ := (support_witness W s P ξ ha he hh).mp hu
    exact ⟨U,hU,hv⟩
  rintro ⟨U,hU,hv⟩
  exact ⟨_,(support_iff W s P ξ U ha hU he hh).mpr hv⟩

end Kasumi.Interaction
#print axioms Kasumi.Interaction.support_shape
#print axioms Kasumi.Interaction.support_iff
#print axioms Kasumi.Interaction.support_witness
#print axioms Kasumi.Interaction.consistency_iff
