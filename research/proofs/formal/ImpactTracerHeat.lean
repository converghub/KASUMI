import ImpactTracerSurfaces

/-! All five heating measurements, with an arbitrary continuous
time window. No derivative of the window and no sign restriction
are required. The coefficient four counts two streams on two strips. -/
noncomputable section
namespace Kasumi.Impact.Solution
open Coupled Wedge Film MeasureTheory

variable (d : Setup) {S : Stack} (w : Window S) {f : ℝ → ℝ}

theorem moment_add {u v : ℝ} {F G : Scalar} (p : timeMoment w f F u) (q : timeMoment w f G v) :
    timeMoment w f (fun z => F z + G z) (u + v) := by
  simp only [timeMoment,mul_add]
  exact ⟨p.1.add q.1,(integral_add p.1 q.1).trans (congrArg₂ (· + ·) p.2 q.2)⟩

theorem tested_moment (F : Mixture Bool → Scalar) (G : Mixture Bool → Bool → Scalar)
    (hs : ∀ M z, F M z = G M true z + G M false z) {u : ℝ}
    (hp : ∀ b i, timeMoment w f (fun z => G (pair d w b z) i z) u) :
    IntegrableOn (tested d w (timeTest f) F) w.box volume ∧
    (∫ z in w.box, tested d w (timeTest f) F z) = 4 * u := by
  have hb (b : Bool) : timeMoment w f (fun z => F (pair d w b z) z) (u + u) := by
    simp only [hs]
    exact moment_add w (hp b true) (hp b false)
  rw [show (4:ℝ)*u = (u+u)+(u+u) by ring]
  simpa only [timeMoment,mul_add,tested,both,timeTest] using moment_add w (hb false) (hb true)

theorem drag_moment (h : S.Oriented) (hf : Continuous f) :
    IntegrableOn (tested d w (timeTest f) drag) w.box volume ∧
    (∫ z in w.box, tested d w (timeTest f) drag z) = 4 * weightedDrag d w f := by
  apply tested_moment d w drag phaseHeating _ (fun b i => phase_drag_time d w b i h hf)
  intro M z
  rw [drag,Fintype.sum_bool]
  rfl

theorem liquid_moment (h : S.Oriented) (hf : Continuous f) :
    IntegrableOn (tested d w (timeTest f) (fun M => loss M false)) w.box volume ∧
    (∫ z in w.box, tested d w (timeTest f) (fun M => loss M false) z) =
      4 * (weightedExposure w f * fluidRate d) := by
  apply tested_moment d w (fun M => loss M false) (fun M i => viscousHeating M i false) _
    (fun b i => phase_liquid_time d w b i h hf)
  intro M z
  simp only [loss,Fintype.sum_bool,viscousHeating]

theorem solid_moment (h : S.Oriented) (hf : Continuous f) :
    IntegrableOn (tested d w (timeTest f) (fun M => loss M true)) w.box volume ∧
    (∫ z in w.box, tested d w (timeTest f) (fun M => loss M true) z) =
      4 * (weightedSteel w f * solidRate d) := by
  apply tested_moment d w (fun M => loss M true) (fun M i => viscousHeating M i true) _
    (fun b i => phase_solid_time d w b i h hf)
  intro M z
  simp only [loss,Fintype.sum_bool,viscousHeating]

theorem heating_marginal (h : S.Oriented) (hf : Continuous f) :
    heating d w (timeTest f) =
      ![4 * weightedFront w f,4 * weightedDrag d w f,4 * (weightedExposure w f * fluidRate d),
        4 * (weightedSteel w f * solidRate d),4 * (weightedExposure w f * jointRate d)] := by
  rw [heating,(drag_moment d w h hf).2,(liquid_moment d w h hf).2,
    (solid_moment d w h hf).2,slip_marginal d w hf]
  have hs : 2 * both (fun r => w.heat (timeTest f r)) = 4 * weightedFront w f := by
    change 2 * (w.heat (fun z => f (z 0)) + w.heat (fun z => f (z 0))) = _
    rw [shock_marginal w hf]
    ring
  rw [hs]

theorem slip_viscous_time (h : S.Oriented) (hf : Continuous f) :
    heating d w (timeTest f) 4 * d.α = heating d w (timeTest f) 2 * d.V := by
  rw [heating_marginal d w h hf]
  change 4 * (weightedExposure w f * jointRate d) * d.α =
    4 * (weightedExposure w f * fluidRate d) * d.V
  unfold jointRate fluidRate
  ring

end Kasumi.Impact.Solution
#print axioms Kasumi.Impact.Solution.moment_add
#print axioms Kasumi.Impact.Solution.tested_moment
#print axioms Kasumi.Impact.Solution.drag_moment
#print axioms Kasumi.Impact.Solution.liquid_moment
#print axioms Kasumi.Impact.Solution.solid_moment
#print axioms Kasumi.Impact.Solution.heating_marginal
#print axioms Kasumi.Impact.Solution.slip_viscous_time
