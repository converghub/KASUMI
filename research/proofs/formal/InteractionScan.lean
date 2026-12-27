import InteractionCornerScan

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

def acceptedCorners (N : ℕ) (ε η : ℝ) (v : Channels) :=
  cornerScan s N (reducePair (response W s) v) ((ε+η)/mass (response W s))

def scannedRadius (H : List ℝ) (N : ℕ) (ε η : ℝ) (v : Channels) :=
  shockSlope a s H.sum * halfRange (acceptedCorners W s N ε η v)

def scannedEstimate (H : List ℝ) (N : ℕ) (ε η : ℝ) (v : Channels) :=
  hullReport P Φ s H N (acceptedCorners W s N ε η v)

variable (hN : 0 < N)
include hN

theorem scan_decision :
    (acceptedCorners W s N ε η v).Nonempty ↔ consistent W s N ε η v :=
  scan_support s hN

include h in
theorem scan_radius :
    scannedRadius W s H N ε η v = hullRadius W s H N ε η v := by
  rw [scannedRadius,acceptedCorners,scan_set,finite_radius s hN h,hullRadius]
  rfl

include h in
theorem scan_estimate :
    scannedEstimate W s P Φ H N ε η v = hullEstimate W s P Φ H N ε η v := by
  rw [scannedEstimate,acceptedCorners,scan_set,finite_report s hN h,hullEstimate]
  rfl

include ha he hh
theorem scan_nonempty :
    (acceptedCorners W s N ε η v).Nonempty ↔
      ∃ U : Buried.Train a, U.points.length=N ∧ canRead W s P U ξ ε η v :=
  (scan_decision W s hN).trans (consistency_iff W s P ξ ha he hh)

include hs hp
include hn hv in
theorem scan_certificate :
    Certificate P ξ z Φ T H (scannedEstimate W s P Φ H N ε η v) (scannedRadius W s H N ε η v) := by
  have hi : consistent W s N ε η v := ⟨_,(support_iff W s P ξ T ha hn he hh).mpr hv⟩
  rw [scan_radius W s hi hN,scan_estimate W s P Φ hi hN]
  exact certified_hull W s P ξ z Φ T hs ha hp hn he hh hv

variable (hc : (acceptedCorners W s N ε η v).Nonempty)
include hc

theorem scan_minimax :
    (∃ Y : Components, ∀ T : Buried.Train a, T.points.length=N → canRead W s P T ξ ε η v →
      Certificate P ξ z Φ T H Y K) ↔ scannedRadius W s H N ε η v ≤ K := by
  have hi := (scan_decision W s hN).mp hc
  rw [scan_radius W s hi hN]
  exact full_hull_minimax W s P ξ z Φ hs ha hp he hh hi

theorem scan_sharp :
    (∀ U : Buried.Train a, U.points.length=N → canRead W s P U ξ ε η v →
      |observedError P Φ U ξ z H| ≤ K) ↔
    |numerical (scannedEstimate W s P Φ H N ε η v)| + scannedRadius W s H N ε η v ≤ K := by
  have hi := (scan_decision W s hN).mp hc
  rw [scan_radius W s hi hN,scan_estimate W s P Φ hi hN]
  exact sharp_magnitude W s P ξ z Φ hs ha hp he hh hi

end Kasumi.Interaction
#print axioms Kasumi.Interaction.scan_decision
#print axioms Kasumi.Interaction.scan_radius
#print axioms Kasumi.Interaction.scan_estimate
#print axioms Kasumi.Interaction.scan_nonempty
#print axioms Kasumi.Interaction.scan_certificate
#print axioms Kasumi.Interaction.scan_minimax
#print axioms Kasumi.Interaction.scan_sharp
