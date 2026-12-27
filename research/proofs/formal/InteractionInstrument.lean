import InteractionNetwork
import InteractionCertified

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
variable (W : Aperture a Ω) (s : Instant a) (P : FlowData) (ξ : ℝ)
variable (m e : Ω → ℝ → Readout) (T : Buried.Train a) {N : ℕ}
    (hn : T.points.length = N) (ha : P.α ≠ 0)
variable (z : ℝ) (Φ : Advance) {H : List ℝ} (hs : Schedule a 0 H)
    (hp : Fan.positive (resultT a P.α Φ H))
    {v : Channels} {η : ℝ} (hh : 0 ≤ η) (h : Calibrated W s P ξ m e T N)
    (hv : gap₁ v (acquired W s P ξ m N) ≤ η)

include hn ha hs hp h hv hh

theorem measured_certificate :
    Certificate P ξ z Φ T H (certify W s P Φ H N (bill W P ξ m e N) η v)
      (localRadius W s N (bill W P ξ m e N) η v H) :=
  certified W s P ξ z Φ T hs ha hp hn (bill_nonnegative W s P ξ m e T hn ha h) hh
    (received W s P ξ m e T hn ha h v hv)

theorem instrument_bound :
    |observedError P Φ T ξ z H| ≤
      |numerical (certify W s P Φ H N (bill W P ξ m e N) η v)| +
        threshold W H N (bill W P ξ m e N) η := by
  have he := measured_certificate W s P ξ m e T hn ha z Φ hs hp hh h hv
  exact he.magnitude.2.trans (add_le_add le_rfl (full_cap W s _ _ _ v hs))

end Kasumi.Interaction
#print axioms Kasumi.Interaction.measured_certificate
#print axioms Kasumi.Interaction.instrument_bound
