import ImpactTracerInventoryCv

/-! Complete material conservation for the actual coupled film.
Independent tests are allowed on either strip and on either stream.
The liquid heat capacity belongs to the same physical state as the
pressure, temperature, relative motion and heat production. -/
noncomputable section
namespace Kasumi.Impact.Solution
open Coupled Wedge Film MeasureTheory

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool) {ψ : Scalar}

def ConservedMass (ψ : Scalar) (F : Current) : Prop :=
  (∀ k, IntegrableOn (F k) w.box volume) ∧
    IntegrableOn (Wedge.work ψ F) w.box volume ∧
    (∫ z in w.box, ∑ k, F k z * dx k ψ z) = 0

theorem transported_masses (h : S.Oriented) (hp : ContDiff ℝ 1 ψ) (hs : w.Supported ψ) :
    (∀ m, ConservedMass w ψ (materialMass d w b i m)) ∧
    ConservedMass w ψ (capacityMass d w b i) :=
  ⟨fun m => ⟨mass_components d w b i h m,material_mass d w b i h hp hs m⟩,
    ⟨capacity_components d w b i h,capacity_mass d w b i h hp hs⟩⟩

theorem transported_outer (h : S.Oriented) {φ : Bool → Scalar}
    (hp : ContDiff ℝ 1 (φ b)) (hs : OuterZero w φ) :
    (∀ m, ConservedMass w (φ b) (materialMass d w b i m)) ∧
    ConservedMass w (φ b) (capacityMass d w b i) :=
  ⟨fun m => ⟨mass_components d w b i h m,material_outer d w b i h hp hs m⟩,
    ⟨capacity_components d w b i h,capacity_outer d w b i h hp hs⟩⟩

theorem heating_by_mass (h : S.Oriented) {f : ℝ → ℝ} (hf : Continuous f) :
    heating d w (timeTest f) =
      ![4 * weightedFront w f,
        4 * (∫ z in w.box, f (z 0) * phaseHeating (pair d w b z) i z),
        4 * ((∫ z in w.box, shearingMass d w b i z * f (z 0)) * fluidRate d),
        4 * ((∫ z in w.box, materialMass d w b i .solid 0 z * f (z 0)) * solidRate d),
        4 * ((∫ z in w.box, shearingMass d w b i z * f (z 0)) * jointRate d)] := by
  rw [heating_marginal d w h hf,(phase_drag_time d w b i h hf).2,
    (shearing_marginal d w b i h hf).2,fixed_marginal d w b i .solid h (by decide) hf,
    show stock w .solid 0 = steelMass w by simp [stock,feed]]
  rfl

end Kasumi.Impact.Solution
#print axioms Kasumi.Impact.Solution.transported_masses
#print axioms Kasumi.Impact.Solution.transported_outer
#print axioms Kasumi.Impact.Solution.heating_by_mass
