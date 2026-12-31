import ImpactDiffuseFrontShared

/-! One volume slice of material germs determines the entire front and all compact window readings at its corresponding shock strength, independently of laboratory speed. -/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Calorimetry

abbrev Slice (τ : ℝ) := (s : ℝ) → GermAt (Envelope.pair τ s)

def profile (τ : ℝ) (G : Plane → ℝ) : Slice τ := fun _ => ↑G

variable (D : Regime) {G : Plane → ℝ}

theorem profile_iff (τ : ℝ) {F : Plane → ℝ} :
    profile τ G = profile τ F ↔ ∀ p : Plane, p 0 = τ → G =ᶠ[𝓝 p] F := by
  refine ⟨fun h p hp => ?_,fun h => funext fun s => Filter.Germ.coe_eq.mpr (h _ rfl)⟩
  have he : G =ᶠ[𝓝 (Envelope.pair τ (p 1))] F := Filter.Germ.coe_eq.mp (congrFun h (p 1))
  rwa [← hp,pair_eta] at he

theorem profile_support (φ : Scalar) :
    ∀ᵐ p ∂recorded (experiment D) φ, p 0 = D.r⁻¹ := by
  have hc : Continuous (fun p : Plane => p 0) :=
    (EuclideanSpace.proj (𝕜:=ℝ) 0).continuous
  rw [transport_formula,Calorimetry.transport]
  apply (ae_map_iff (projected D).measurable.aemeasurable (p:=fun p => p 0 = D.r⁻¹)
    (isClosed_eq hc continuous_const).measurableSet).mpr
  exact Eventually.of_forall fun _ => rfl

theorem profile_points (h : profile D.r⁻¹ G = profile D.r⁻¹ (energy D)) (y : ℝ) :
    frontHeat D G y = D.heating ∧ frontWork D G y = D.work := by
  have he := ((profile_iff _).mp h (hiddenState D y) rfl).eq_of_nhds
  simp [frontHeat,frontWork,he]

theorem profile_windows (hg : law (experiment D) G)
    (h : profile D.r⁻¹ G = profile D.r⁻¹ (energy D)) (s : Sensor (experiment D)) :
    Calorimetry.shock (experiment D) G s.φ =
      Calorimetry.shock (experiment D) (energy D) s.φ ∧
    Flow.work (mesh D) (loads (experiment D) G) s.φ = Flow.work (mesh D) (loading D) s.φ := by
  have he : ∫ p in positive, (G - (experiment D).F) p ∂recorded (experiment D) s.φ = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae (profile_support D s.φ)] with p hp
    exact sub_eq_zero.mpr (((profile_iff _).mp h p hp).eq_of_nhds)
  obtain ⟨hw,hs⟩ := (balance (automatically D hg) s).2.2.2
  rw [he,add_zero] at hw
  rw [he,sub_zero] at hs
  exact ⟨hs,hw⟩

theorem same_slice (E : Regime) : D.r⁻¹ = E.r⁻¹ ↔ D.mach = E.mach := by
  rw [inv_inj,Regime.r,Regime.r]
  constructor <;> intro h <;> linarith only [h]

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.profile_iff
#print axioms Kasumi.Impact.Atlas.DiffuseFront.profile_support
#print axioms Kasumi.Impact.Atlas.DiffuseFront.profile_points
#print axioms Kasumi.Impact.Atlas.DiffuseFront.profile_windows
#print axioms Kasumi.Impact.Atlas.DiffuseFront.same_slice
