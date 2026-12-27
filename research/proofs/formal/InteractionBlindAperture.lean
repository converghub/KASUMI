import InteractionBlindWidths
import InteractionExposure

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
variable (G : Blind) (s : Instant a) {N : ℕ} {u : ℝ} {Ω : Type*} [MeasurableSpace Ω]
variable (P : FlowData) (T : Buried.Train a) (ξ : ℝ)
    (ha : P.α≠0) (hn : T.points.length=N)
variable {ε η : ℝ} (he : 0 ≤ ε) (hh : 0 ≤ η) (hb : ε+η=G.e)

def invResponse (W : Aperture a Ω) := (mass (response W s))⁻¹

theorem inv_response (W : Aperture a Ω) : invResponse s W = lag a s / exposure W := by
  rw [invResponse,response_mass,inv_div]

theorem attainable_response (hu : 0 < u) : ∃ W : Aperture a ℝ, invResponse s W = u := by
  let μ := (volume : Measure ℝ).restrict (Icc 0 u⁻¹)
  have hm : μ.real univ = u⁻¹ := by
    simp only [μ,Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter,
      Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal (inv_pos.mpr hu).le]
  have hp : 0 < μ.real univ := by rw [hm]; exact inv_pos.mpr hu
  let W := instantView μ hp s (fun _ => (0,0))
  have hi : exposure W = μ.real univ * lag a s := by
    simp only [W,exposure,instantView,integral_const,smul_eq_mul]
  refine ⟨W,?_⟩
  have ht := Buried.lag_pos a s.property.1
  rw [inv_response,hi,hm]
  field_simp

include ha he hh hb

theorem at_response (W : Aperture a Ω) :
    canRead W s P T ξ ε η G.c ↔
      gap₁ (rescale (invResponse s W) G.c) (expected T s) ≤ invResponse s W*G.e := by
  rw [normalized W s P T ξ 0 ha he hh,signals_exact s.property _ _ _ _ ha,hb,
    div_eq_inv_mul]
  rfl

include hn

theorem all_responses (W : Aperture a Ω) (hw : invResponse s W ∈ Icc G.low G.high)
    (h : canRead W s P T ξ ε η G.c) : expected T s ∈ blindSet G s N :=
  (blind_equiv G s ((train_image s N).mpr ⟨T,hn,rfl⟩)).mpr
    ⟨_,hw,(at_response G s P T ξ ha he hh hb W).mp h⟩

theorem some_response :
    expected T s ∈ blindSet G s N ↔
      ∃ W : Aperture a ℝ, invResponse s W ∈ Icc G.low G.high ∧ canRead W s P T ξ ε η G.c := by
  constructor
  · intro hv
    obtain ⟨u,hu,heq⟩ := (blind_equiv G s hv.1).mp hv
    obtain ⟨W,hW⟩ := attainable_response s (G.pos.trans_le hu.1)
    refine ⟨W,hW.symm ▸ hu,(at_response G s P T ξ ha he hh hb W).mpr ?_⟩
    rwa [hW]
  rintro ⟨W,hw,hv⟩
  exact all_responses G s P T ξ ha hn he hh hb W hw hv

end Kasumi.Interaction
#print axioms Kasumi.Interaction.inv_response
#print axioms Kasumi.Interaction.attainable_response
#print axioms Kasumi.Interaction.at_response
#print axioms Kasumi.Interaction.all_responses
#print axioms Kasumi.Interaction.some_response
