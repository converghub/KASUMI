import InteractionCapture
import InteractionOptimal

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

/-! These functions consume the observed traces and the supplied error radii.
Their arguments contain the window geometry and the count, with no pressure list. -/
def samples (N : ℕ) (w : Ω) :=
  sectionPair (ξ+P.D*(W.time w)) (ξ+4*N+P.D*(W.time w))
    (photo P (W.time w) (m w))
def errors (N : ℕ) (w : Ω) :=
  ∫ x in ξ+P.D*(W.time w)..ξ+4*N+P.D*(W.time w),
    localError (a:=a) P (W.time w) (m w) (e w) x
def bill (N : ℕ) := ∫ w, errors W P ξ m e N w ∂W.μ
def acquired (N : ℕ) := combine (response W s) (samples W P ξ m N)

structure Calibrated (N : ℕ) : Prop where
  image : finiteData (response W s) (samples W P ξ m N)
  cost : Integrable (errors W P ξ m e N) W.μ
  resolve : ∀ᵐ w ∂W.μ, Resolved P T ξ (W.time w) (W.cross w) (m w) (e w)

include hn ha
theorem samples_fit (h : Calibrated W s P ξ m e T N) :
    rawFits W s P T ξ (bill W P ξ m e N) (samples W P ξ m N) := by
  have hf : finiteData (response W s) (exposed W P T ξ) := by
    rw [expose_eq W s P T ξ 0 ha]
    exact finite_profile _ _
  refine ⟨h.image,?_⟩
  apply integral_mono_ae (cost_finite _ h.image hf) h.cost
  filter_upwards [h.resolve] with w hw
  have hh := capture_bound P T ξ (W.time w) (W.cross w) ha (W.time w).property _ _ hw
  rw [imagePair,lineError,finish,hn] at hh
  exact hh

theorem bill_nonnegative (h : Calibrated W s P ξ m e T N) :
    0 ≤ bill W P ξ m e N :=
  (integral_nonneg (fun _ => gap_nonneg _ _)).trans (samples_fit W s P ξ m e T hn ha h).2

theorem received (h : Calibrated W s P ξ m e T N) (v : Channels) {η : ℝ}
    (hv : gap₁ v (acquired W s P ξ m N) ≤ η) :
    canRead W s P T ξ (bill W P ξ m e N) η v :=
  ⟨_,samples_fit W s P ξ m e T hn ha h,hv⟩

end Kasumi.Interaction
#print axioms Kasumi.Interaction.samples_fit
#print axioms Kasumi.Interaction.bill_nonnegative
#print axioms Kasumi.Interaction.received
