import InteractionCorrectBound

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

/-- Reconstruct from the measured pair and public parameters alone. -/
def certify (H : List ℝ) (N : ℕ) (ε η : ℝ) (v : Channels) :=
  posterior P Φ s H N (view W s N ε η v)

structure Certificate (H : List ℝ) (Y : Components) (b : ℝ) : Prop where
  all : Within b (weakComponents P T ξ z Φ H) Y
  closed : closeSum Y = trialGain P.D P.B z P.α P.L P.hL T Φ H
  time : (weakComponents P T ξ z Φ H).time = Y.time
  iterate : (weakComponents P T ξ z Φ H).iterate = Y.iterate
  signed : |observedError P Φ T ξ z H - numerical Y| ≤ b
  magnitude : max 0 (|numerical Y|-b) ≤ |observedError P Φ T ξ z H| ∧
    |observedError P Φ T ξ z H| ≤ |numerical Y|+b

include hs hp hn
theorem data_delta (C : DataBall) :
    Deltas (shockSlope a s H.sum) (dragSlope a s H.sum) C (expected T s)
      (weakComponents P T ξ z Φ H) (posterior P Φ s H N C) := by
  rw [←baseline_eq P Φ s T ξ z hs hn hp]
  exact report_delta ..

include ha he hh hv
theorem certified :
    Certificate P ξ z Φ T H (certify W s P Φ H N ε η v) (localRadius W s N ε η v H) := by
  let C := view W s N ε η v
  have hb := in_interval C ((in_view W s N ε η v P T ξ ha hn he hh).mp hv)
  have hd := data_delta s P ξ z Φ T hs hp hn C
  obtain ⟨h₁,h₂⟩ := slope_bounds (a:=a) s.property.1 (end_time hs).1
  have hsum := corrected_total h₁ h₂ hd hb
  rw [last_three P Φ T ξ z hs hp] at hsum
  exact ⟨corrected_bound h₁ h₂ hd hb,posterior_close P Φ s T z hs hn hp C,
    hd.time,hd.iterate,hsum,absolute_bounds hsum⟩

theorem signed_interval :
    let b := localRadius W s N ε η v H
    let Y := certify W s P Φ H N ε η v
    observedError P Φ T ξ z H ∈ Icc (numerical Y-b) (numerical Y+b) ∧
    b ≤ threshold W H N ε η := by
  have h := abs_le.mp (certified W s P ξ z Φ T hs ha hp hn he hh hv).signed
  exact ⟨⟨by linarith only [h.1],by linarith only [h.2]⟩,full_cap W s N ε η v hs⟩

end Kasumi.Interaction
#print axioms Kasumi.Interaction.data_delta
#print axioms Kasumi.Interaction.certified
#print axioms Kasumi.Interaction.signed_interval
