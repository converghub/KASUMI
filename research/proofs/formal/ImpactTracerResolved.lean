import ImpactTracerAxial

/-! Transversely resolved mass and volume measurements. A probe on
the square may be discontinuous or unbounded, as long as it is in
L¹. The product formulas are not assertions of no flow through an
arbitrary cross-section. The third velocity need not vanish. -/
noncomputable section
namespace Kasumi.Impact.Solution
open Coupled Wedge Film MeasureTheory

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool) {f : ℝ → ℝ}

def resolvedMoment (f : ℝ → ℝ) (F : Scalar) (c : ℝ) : Prop :=
  ∀ g : ℝ × ℝ → ℝ, IntegrableOn g crossSquare volume →
    IntegrableOn (fun z => g (z 2,z 3) * (f (z 0) * F z)) w.box volume ∧
    (∫ z in w.box, g (z 2,z 3) * (f (z 0) * F z)) = (∫ y in crossSquare, g y) * c

theorem resolved_moment {F Q : Scalar} {c : ℝ} (hm : timeMoment w f F c)
    (hq : AxialDensity Q) (he : ∀ z ∈ w.box, F z = Q z) : resolvedMoment w f F c := by
  intro g hg
  have h' : (fun z => f (z 0) * F z) =ᵐ[volume.restrict w.box] fun z => f (z 0) * Q z := by
    filter_upwards [Second.box_ae w] with z hz
    rw [he z hz]
  have hv : AxialDensity (fun z => f (z 0) * Q z) := by
    intro z p ht hx
    simp only [ht,hq z p ht hx]
  obtain ⟨hi,hu⟩ := cross_factor w hv (Integrable.congr hm.1 h') hg
  have hw : (fun z => g (z 2,z 3) * (f (z 0) * F z)) =ᵐ[volume.restrict w.box]
      fun z => g (z 2,z 3) * (f (z 0) * Q z) := by
    filter_upwards [Second.box_ae w] with z hz
    rw [he z hz]
  refine ⟨Integrable.congr hi hw.symm,?_⟩
  rw [integral_congr_ae hw,hu,←integral_congr_ae h',hm.2]

theorem mass_resolved (m : Matter) (h : S.Oriented) (hf : Continuous f) :
    resolvedMoment w f (materialMass d w b i m 0)
      (∫ t in w.start..w.finish, stock w m t * f t) := by
  apply resolved_moment w _ (uniform_mass d w b i m) (fun _ _ => rfl)
  simpa only [timeMoment,mul_comm (materialMass d w b i m 0 _) _]
    using mass_marginal d w b i m h hf

theorem drag_resolved (h : S.Oriented) (hf : Continuous f) :
    resolvedMoment w f (fun z => phaseHeating (pair d w b z) i z) (weightedDrag d w f) := by
  refine resolved_moment w (phase_drag_time d w b i h hf) ?_
    (fun z hz => liquid_drag_mass d w b i z hz)
  intro z p ht hx
  simp only [ht,uniform_mass d w b i .liquid z p ht hx]

theorem liquid_resolved (h : S.Oriented) (hf : Continuous f) :
    resolvedMoment w f (fun z => viscousHeating (pair d w b z) i false z)
      (weightedExposure w f * fluidRate d) := by
  refine resolved_moment w (phase_liquid_time d w b i h hf) ?_
    (fun z hz => (phase_viscosity_mass d w b i z h hz).1)
  intro z p ht hx
  simp only [uniform_shear d w b i z p ht hx]

theorem solid_resolved (h : S.Oriented) (hf : Continuous f) :
    resolvedMoment w f (fun z => viscousHeating (pair d w b z) i true z)
      (weightedSteel w f * solidRate d) := by
  refine resolved_moment w (phase_solid_time d w b i h hf) ?_
    (fun z hz => (phase_viscosity_mass d w b i z h hz).2)
  intro z p ht hx
  simp only [uniform_mass d w b i .solid z p ht hx]

end Kasumi.Impact.Solution
#print axioms Kasumi.Impact.Solution.resolved_moment
#print axioms Kasumi.Impact.Solution.mass_resolved
#print axioms Kasumi.Impact.Solution.drag_resolved
#print axioms Kasumi.Impact.Solution.liquid_resolved
#print axioms Kasumi.Impact.Solution.solid_resolved
