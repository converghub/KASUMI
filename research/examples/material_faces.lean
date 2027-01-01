import material_force
import Mathlib.Data.Real.Sqrt

/-! A solid pulse next to quiescent water and gas. Both fluid layers
have the same reference pressure coefficient. Their reference mass
densities may differ since the particle velocities vanish identically. -/
noncomputable section
namespace Kasumi.FreeBoundary.Material.Pulse
open Coupled hiding elastic

def fluidStretch := Real.sqrt (3/283)

def fluidF : Mat := ![![6,0,0],![0,1,0],![0,0,fluidStretch]]

def fluidTraction : Vec := fun i => first 0 1 fluidF i 2

theorem fluid_positive : 0 < fluidStretch := by
  unfold fluidStretch
  positivity

theorem fluid_jac : jac fluidF = 6*fluidStretch ∧ 0 < jac fluidF := by
  have h : jac fluidF = 6*fluidStretch := by simp [jac,fluidF,Matrix.det_fin_three]
  exact ⟨h,h.symm ▸ mul_pos (by norm_num) fluid_positive⟩

theorem fluid_value : fluidTraction = ![0,0,-283/18] := by
  have h : (jac fluidF)^2 = 36*(3/283) := by
    rw [fluid_jac.1,mul_pow,fluidStretch,Real.sq_sqrt (by norm_num)]
    norm_num
  funext i
  simp only [fluidTraction,first,h]
  fin_cases i <;> simp [Impact.Solid.cofactor,Matrix.adjugate_fin_three,fluidF]
  norm_num

theorem contact (n t z : ℝ) (hz : z = -2 ∨ z = 0) :
    traction n t z = fluidTraction ∧ power n t z = 0 ∧
    shift n t z = 0 ∧ speed n t z = 0 ∧ slope n t z = 0 := by
  have hb := boundary n t z hz
  refine ⟨?_,boundary_power n t z hz,hb⟩
  rw [traction_value,fluid_value,hb.2.2]
  norm_num

/-- The spatial maps on each side of z = 0. -/
def layer (w : ℝ → ℝ) (r : ℝ) (X : Vec) : Vec := ![6*X 0,X 1+w (X 2),r*X 2]

theorem layer_gradient {w : ℝ → ℝ} {s r : ℝ} {X : Vec}
    (h : HasDerivAt w s (X 2)) :
    (fun i j => fderiv ℝ (layer w r) X (Pi.single j 1) i) =
      (![![6,0,0],![0,1,s],![0,0,r]] : Mat) := by
  have hx := (hasFDerivAt_apply (𝕜 := ℝ) 0 X).const_smul (6:ℝ)
  have hy := (hasFDerivAt_apply (𝕜 := ℝ) 1 X).add
    (h.comp_hasFDerivAt X (hasFDerivAt_apply 2 X))
  have hz := (hasFDerivAt_apply (𝕜 := ℝ) 2 X).const_smul r
  simp only [Function.comp_def] at hy
  have hf (k : Axis) : DifferentiableAt ℝ (fun Y => layer w r Y k) X := by
    fin_cases k
    · exact hx.differentiableAt
    · exact hy.differentiableAt
    · exact hz.differentiableAt
  have hg := fderiv_pi (φ := fun k Y => layer w r Y k) hf
  funext i j
  change fderiv ℝ (fun Y k => layer w r Y k) X _ i = _
  rw [hg,ContinuousLinearMap.pi_apply]
  fin_cases i
  · change fderiv ℝ (fun Y : Vec => (6:ℝ) • Y 0) X _ = _
    rw [hx.fderiv]
    fin_cases j <;> simp [Pi.single_apply]
  · change fderiv ℝ (fun Y : Vec => Y 1 + w (Y 2)) X _ = _
    rw [hy.fderiv]
    fin_cases j <;> simp [Pi.single_apply]
  · change fderiv ℝ (fun Y : Vec => r • Y 2) X _ = _
    rw [hz.fderiv]
    fin_cases j <;> simp [Pi.single_apply]

def solidPlace (n t : ℝ) := layer (shift n t) 1
def fluidPlace := layer (fun _ => 0) fluidStretch

theorem solid_gradient (n t : ℝ) (X : Vec) :
    (fun i j => fderiv ℝ (solidPlace n t) X (Pi.single j 1) i) = axial 6 1 (slope n t (X 2)) :=
  layer_gradient (space_slope n t (X 2))

theorem fluid_gradient (X : Vec) :
    (fun i j => fderiv ℝ fluidPlace X (Pi.single j 1) i) = fluidF :=
  layer_gradient (hasDerivAt_const (X 2) (0:ℝ))

theorem placement_match (n t : ℝ) {X : Vec} (hz : X 2 = 0) :
    solidPlace n t X = fluidPlace X := by
  simp only [solidPlace,fluidPlace,layer,hz,
    (boundary n t 0 (.inr rfl)).1,mul_zero]

theorem still (z : ℝ) (ρ : ℝ) :
    (∀ i : Axis, HasDerivAt (fun _ : ℝ => fluidTraction i) (ρ * 0) z) ∧
    HasDerivAt (fun _ : ℝ => old 0 1 fluidF) (0:ℝ) z := by
  simp only [mul_zero]
  exact ⟨fun i => hasDerivAt_const z _,hasDerivAt_const z _⟩

end Kasumi.FreeBoundary.Material.Pulse
end
#print axioms Kasumi.FreeBoundary.Material.Pulse.fluid_positive
#print axioms Kasumi.FreeBoundary.Material.Pulse.fluid_jac
#print axioms Kasumi.FreeBoundary.Material.Pulse.fluid_value
#print axioms Kasumi.FreeBoundary.Material.Pulse.contact
#print axioms Kasumi.FreeBoundary.Material.Pulse.layer_gradient
#print axioms Kasumi.FreeBoundary.Material.Pulse.solid_gradient
#print axioms Kasumi.FreeBoundary.Material.Pulse.fluid_gradient
#print axioms Kasumi.FreeBoundary.Material.Pulse.placement_match
#print axioms Kasumi.FreeBoundary.Material.Pulse.still
