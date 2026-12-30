import ImpactTracerViscosity

/-! Time marginals of the three actual volume heating densities.
The two viscous losses use different mass measures. Drag uses all
of the liquid. Each assertion is for one stream on one strip. -/
noncomputable section
namespace Kasumi.Impact.Solution
open Coupled Wedge Film MeasureTheory

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool) {f : ℝ → ℝ}

def weightedExposure (f : ℝ → ℝ) :=
  waterMass S * (∫ t in w.start..w.finish, f t) -
  if S.water.delta S.load < 0
  then Release.uptake S * ∫ t in S.arrive..w.finish, (t-S.arrive)*f t
  else 0

def weightedDrag (f : ℝ → ℝ) :=
  waterMass S * ∫ t in w.start..w.finish, drift d t ^ 2 * f t

def weightedSteel (f : ℝ → ℝ) := steelMass w * ∫ t in w.start..w.finish, f t

def timeMoment (f : ℝ → ℝ) (F : Scalar) (c : ℝ) : Prop :=
  IntegrableOn (fun z => f (z 0) * F z) w.box volume ∧
    (∫ z in w.box, f (z 0) * F z) = c

theorem moment_congr {F G : Scalar} {u : ℝ}
    (hh : IntegrableOn G w.box volume) (he : (∫ z in w.box, G z) = u)
    (hc : ∀ z ∈ w.box, f (z 0) * F z = G z) : timeMoment w f F u := by
  have ha : (fun z => f (z 0) * F z) =ᵐ[volume.restrict w.box] G := by
    filter_upwards [Second.box_ae w] with z hz
    exact hc z hz
  exact ⟨Integrable.congr hh ha.symm,(integral_congr_ae ha).trans he⟩

theorem phase_drag_time (h : S.Oriented) (hf : Continuous f) :
    timeMoment w f (fun z => phaseHeating (pair d w b z) i z) (weightedDrag d w f) := by
  have hg : Continuous (fun t => drift d t ^ 2 * f t) := by unfold drift; fun_prop
  have hi := (mass_marginal d w b i .liquid h hg).1
  have he := fixed_marginal d w b i .liquid h (by decide) hg
  rw [show stock w .liquid 0 = waterMass S by simp [stock,feed]] at he
  refine moment_congr w hi he ?_
  intro z hz
  rw [liquid_drag_mass d w b i z hz]
  ring

theorem phase_liquid_time (h : S.Oriented) (hf : Continuous f) :
    timeMoment w f (fun z => viscousHeating (pair d w b z) i false z)
      (weightedExposure w f * fluidRate d) := by
  obtain ⟨hi,he⟩ := shearing_marginal d w b i h hf
  apply moment_congr w (G := fun z => shearingMass d w b i z * f (z 0) * fluidRate d)
  · exact hi.mul_const _
  · rw [integral_mul_const,he]
    rfl
  intro z hz
  rw [(phase_viscosity_mass d w b i z h hz).1]
  ring

theorem phase_solid_time (h : S.Oriented) (hf : Continuous f) :
    timeMoment w f (fun z => viscousHeating (pair d w b z) i true z)
      (weightedSteel w f * solidRate d) := by
  have hi := (mass_marginal d w b i .solid h hf).1
  have he := fixed_marginal d w b i .solid h (by decide) hf
  rw [show stock w .solid 0 = steelMass w by simp [stock,feed]] at he
  apply moment_congr w (G := fun z => materialMass d w b i .solid 0 z * f (z 0) * solidRate d)
  · exact hi.mul_const _
  · rw [integral_mul_const,he]
    rfl
  intro z hz
  rw [(phase_viscosity_mass d w b i z h hz).2]
  ring

end Kasumi.Impact.Solution
#print axioms Kasumi.Impact.Solution.moment_congr
#print axioms Kasumi.Impact.Solution.phase_drag_time
#print axioms Kasumi.Impact.Solution.phase_liquid_time
#print axioms Kasumi.Impact.Solution.phase_solid_time
