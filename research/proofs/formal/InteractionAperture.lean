import InteractionChannels
import InteractionSplit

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
variable {u v : Channels} {δ ε η : ℝ}

/-! Points of Ω may encode a continuum of exposure times and transverse
    locations, disconnected masks, a weighted mesh, or their combinations. -/
structure Aperture (a : Range) (Ω : Type*) [MeasurableSpace Ω] where
  μ : Measure Ω
  time : Ω → Instant a
  cross : Ω → Cross
  finite : Integrable (fun x => lag a (time x)) μ
  positive : 0 < ∫ x, lag a (time x) ∂μ

variable (W : Aperture a Ω) (s : Instant a) (P : FlowData) (T : Buried.Train a) (ξ z : ℝ)

def exposure := ∫ x, lag a (W.time x) ∂W.μ

theorem exposure_pos : 0 < exposure W := W.positive

def response : Response Ω where
  μ := W.μ
  scale x := lag a (W.time x)/lag a s
  nonneg x := (div_pos (Buried.lag_pos a (W.time x).property.1) (Buried.lag_pos a s.property.1)).le
  finite := W.finite.div_const _
  positive := by
    rw [integral_div]
    exact div_pos W.positive (Buried.lag_pos a s.property.1)

theorem response_mass : mass (response W s) = exposure W / lag a s := by
  simp only [mass,response,exposure,integral_div]

def exposed (x : Ω) := pairAt P T ξ (W.time x) (W.cross x)

def rawFits (ε : ℝ) (f : Ω → Channels) :=
  finiteData (response W s) f ∧ (∫ x, gap₁ (f x) (exposed W P T ξ x) ∂W.μ) ≤ ε

def canRead (ε η : ℝ) (v : Channels) :=
  ∃ f, rawFits W s P T ξ ε f ∧ gap₁ v (combine (response W s) f) ≤ η

theorem expose_eq (ha : P.α≠0) :
    exposed W P T ξ = profile (response W s) (signals P.D P.B z P.α T s) := by
  funext x
  exact detector_rescale P T ξ (W.time x) (W.cross x) ha (W.time x).property s.property z

theorem raw_iff (ha : P.α≠0) (f : Ω → Channels) :
    rawFits W s P T ξ ε f ↔ fits (response W s) ε (signals P.D P.B z P.α T s) f := by
  rw [rawFits,expose_eq W s P T ξ z ha]
  rfl

theorem combined_iff (ha : P.α≠0) :
    canRead W s P T ξ ε η v ↔ possible (response W s) ε η (signals P.D P.B z P.α T s) v := by
  simp only [canRead,possible,raw_iff W s P T ξ z ha]

theorem normalized (ha : P.α≠0) (he : 0 ≤ ε) (hh : 0 ≤ η) :
    canRead W s P T ξ ε η v ↔
      gap₁ (reducePair (response W s) v) (signals P.D P.B z P.α T s) ≤ (ε+η)/mass (response W s) :=
  (combined_iff W s P T ξ z ha).trans (normalized_iff _ he hh)

theorem noiseless (ha : P.α≠0) :
    combine (response W s) (exposed W P T ξ) =
      (4*exposure W*Buried.testSum T.points rate,4*exposure W*Buried.testSum T.points partner) := by
  rw [expose_eq W s P T ξ 0 ha,combine_profile,response_mass,signals_exact s.property _ _ _ _ ha]
  have hl := Buried.lag_pos a s.property.1
  ext <;> simp only [expected,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp <;> ring

end Kasumi.Interaction
#print axioms Kasumi.Interaction.exposure_pos
#print axioms Kasumi.Interaction.response_mass
#print axioms Kasumi.Interaction.expose_eq
#print axioms Kasumi.Interaction.raw_iff
#print axioms Kasumi.Interaction.combined_iff
#print axioms Kasumi.Interaction.normalized
#print axioms Kasumi.Interaction.noiseless
