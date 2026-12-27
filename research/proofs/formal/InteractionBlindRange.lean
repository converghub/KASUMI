import InteractionBlindAperture
import InteractionHullBound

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

def couldRead (ε η : ℝ) :=
  ∃ W : Aperture a ℝ, invResponse s W ∈ Icc G.low G.high ∧ canRead W s P T ξ ε η G.c

def blindRadius (H : List ℝ) (N : ℕ) := shockSlope a s H.sum * halfRange (blindSet G s N)
def blindEstimate (H : List ℝ) (N : ℕ) := hullReport P Φ s H N (blindSet G s N)

include ha he hh hb
theorem blind_witness {u : Channels} :
    u ∈ blindSet G s N ↔
    ∃ U : Buried.Train a, U.points.length=N ∧ couldRead G s P ξ U ε η ∧ expected U s = u := by
  constructor
  · intro hu
    obtain ⟨U,hU,rfl⟩ := (train_image s N).mp hu.1
    exact ⟨U,hU,(some_response G s P U ξ ha hU he hh hb).mp hu,rfl⟩
  rintro ⟨U,hU,hv,rfl⟩
  exact (some_response G s P U ξ ha hU he hh hb).mpr hv

include hs hp
include hn in
theorem blind_certificate (hv : couldRead G s P ξ T ε η) :
    Certificate P ξ z Φ T H (blindEstimate G s P Φ H N) (blindRadius G s H N) := by
  have hi := (some_response G s P T ξ ha hn he hh hb).mpr hv
  exact hull_certificate P Φ s T ξ z hs hn hp (blind_widths G s ⟨_,hi⟩) hi

theorem blind_extreme {w : Channels} (hw : w ∈ blindSet G s N) :
    let Y := blindEstimate G s P Φ H N
    let d := -shockSlope a s H.sum * (together w - midValue (blindSet G s N) together)
    ∃ U : Buried.Train a, U.points.length=N ∧ couldRead G s P ξ U ε η ∧
      (weakComponents P U ξ z Φ H).space - Y.space = d ∧
      observedError P Φ U ξ z H - numerical Y = d := by
  obtain ⟨U,hU,hv,rfl⟩ := (blind_witness G s P ξ ha he hh hb).mp hw
  have hd := weak_hull_delta P Φ s U ξ z hs hU hp (blindSet G s N)
  refine ⟨U,hU,hv,hd.space,?_⟩
  rw [←last_three P Φ U ξ z hs hp]
  exact hull_total hd

include h
theorem blind_high :
    let Y := blindEstimate G s P Φ H N
    let d := blindRadius G s H N
    ∃ U : Buried.Train a, U.points.length=N ∧ couldRead G s P ξ U ε η ∧
      (weakComponents P U ξ z Φ H).space - Y.space = d ∧
      observedError P Φ U ξ z H - numerical Y = d := by
  obtain ⟨w,hw,heq⟩ := (blind_widths G s h).sum.low
  have hu := blind_extreme G s P ξ z Φ hs ha hp he hh hb hw
  have hr : -shockSlope a s H.sum * (together w - midValue (blindSet G s N) together)
      = blindRadius G s H N := by
    rw [heq,blindRadius,halfRange,rangeSize,midValue]
    ring
  dsimp only at hu
  rw [hr] at hu
  exact hu

theorem blind_low :
    let Y := blindEstimate G s P Φ H N
    let d := -blindRadius G s H N
    ∃ U : Buried.Train a, U.points.length=N ∧ couldRead G s P ξ U ε η ∧
      (weakComponents P U ξ z Φ H).space - Y.space = d ∧
      observedError P Φ U ξ z H - numerical Y = d := by
  obtain ⟨w,hw,heq⟩ := (blind_widths G s h).sum.high
  have hu := blind_extreme G s P ξ z Φ hs ha hp he hh hb hw
  have hr : -shockSlope a s H.sum * (together w - midValue (blindSet G s N) together)
      = -blindRadius G s H N := by
    rw [heq,blindRadius,halfRange,rangeSize,midValue]
    ring
  dsimp only at hu
  rw [hr] at hu
  exact hu

end Kasumi.Interaction
#print axioms Kasumi.Interaction.blind_witness
#print axioms Kasumi.Interaction.blind_certificate
#print axioms Kasumi.Interaction.blind_extreme
#print axioms Kasumi.Interaction.blind_high
#print axioms Kasumi.Interaction.blind_low
