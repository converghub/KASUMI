import traction_rate
import traction_slab
import free_map

/-! A family with a sharp transition between solvability and incompatibility.
The interface condition is supplied separately by the localization argument. -/
noncomputable section
namespace Kasumi.FreeBoundary.Traction
open Coupled Set

def perturbed (d : Drift) (c α : ℝ) (x : Vec) :=
  d.launch c x + α • Drift.cross id x

theorem perturbed_rate (d : Drift) (c α : ℝ) (x : Vec) :
    shearSpeed (perturbed d c α) x = shearSpeed d.U x + 2*α := by
  have he (i j : Axis) : spatial (perturbed d c α) x i j =
      c * eye i j + spatial d.U x i j + α * spatial (Drift.cross id) x i j := by
    change fderiv ℝ (fun y : Vec => c • id y + d.U y + α • Drift.cross id y) x
      (Pi.single j 1) i = _
    rw [((((hasFDerivAt_id (𝕜 := ℝ) x).const_smul c).add
      (d.smooth.differentiable le_rfl x).hasFDerivAt).add
      (((Drift.cross_smooth contDiff_id).differentiable le_rfl x).hasFDerivAt.const_smul α)).fderiv]
    simp [spatial,eye,Pi.single_apply,eq_comm]
  simp [shearSpeed,he,eye,Drift.cross_gradient contDiff_id]
  ring

def quadraticLaunch (u : Vec) (c α β : ℝ) (x : Vec) :=
  c • x + u + Drift.cross (fun y => α*y + β*y^2) x

theorem quadratic_smooth (u : Vec) (c α β : ℝ) :
    ContDiff ℝ 2 (quadraticLaunch u c α β) := by
  let e : ℝ →L[ℝ] Vec := ContinuousLinearMap.single ℝ (fun _ : Axis => ℝ) 0
  have hg : ContDiff ℝ 2 (fun y : ℝ => α*y + β*y^2) :=
    (contDiff_const.mul contDiff_id).add (contDiff_const.mul (contDiff_id.pow 2))
  exact ((contDiff_id.const_smul c).add contDiff_const).add
    (e.contDiff.comp (hg.comp (contDiff_apply ℝ ℝ 1)))

theorem quadratic_rate (u : Vec) (c α β : ℝ) (x : Vec) :
    shearSpeed (quadraticLaunch u c α β) x = 2*(α + 2*β*x 1) := by
  let g : ℝ → ℝ := fun y => α*y + β*y^2
  have hg : ContDiff ℝ 1 g :=
    (contDiff_const.mul contDiff_id).add (contDiff_const.mul (contDiff_id.pow 2))
  have hd : HasDerivAt g (α + 2*β*x 1) (x 1) := by
    refine (((hasDerivAt_id' (x 1)).const_mul α).add
      (((hasDerivAt_id' (x 1)).pow 2).const_mul β)).congr_deriv ?_
    ring
  have he (i j : Axis) : spatial (quadraticLaunch u c α β) x i j =
      c * eye i j + spatial (Drift.cross g) x i j := by
    change fderiv ℝ (fun y : Vec => c • id y + u + Drift.cross g y) x
      (Pi.single j 1) i = _
    rw [((((hasFDerivAt_id (𝕜 := ℝ) x).const_smul c).add_const u).add
      ((Drift.cross_smooth hg).differentiable le_rfl x).hasFDerivAt).fderiv]
    simp [spatial,eye,Pi.single_apply,eq_comm]
  simp [shearSpeed,he,eye,Drift.cross_gradient hg,hd.deriv]

/-- A uniform translating background is compatible with every partition. -/
def uniformDrift (u : Vec) : Drift where
  U _ := u
  smooth := contDiff_const
  shift _ _ := rfl
  div x := by simp [spatial,trace]
  unit x a := by simp [spatial,jac,Matrix.det_fin_three,eye]

theorem uniform_quiet (u : Vec) (b : Body) : (uniformDrift u).quiet b := by
  have hz : ∀ x, spatial (uniformDrift u).U x = 0 := by
    intro x
    funext i j
    simp [uniformDrift,spatial]
  simp [Drift.quiet,hz]

theorem quadratic_coefficients (u : Vec) (c α β : ℝ)
    (hn : ∀ p ∈ threePhase.region, p 1 = 0 ∨ p 1 = -1 →
      shearSpeed (quadraticLaunch u c α β) p = 0) : α = 0 ∧ β = 0 := by
  let p : Vec := Pi.single 1 (-1)
  have ho : (0 : Vec) ∈ threePhase.region := by simp [threePhase]
  have hp : p ∈ threePhase.region := by
    simp [p,threePhase,Metric.mem_closedBall,Pi.norm_single]
  have hy : p 1 = -1 := by simp [p]
  have ha := hn 0 ho (.inl rfl)
  have hb := hn p hp (.inr hy)
  simp only [quadratic_rate,Pi.zero_apply,hy] at ha hb
  constructor <;> linarith

end Kasumi.FreeBoundary.Traction
end
#print axioms Kasumi.FreeBoundary.Traction.perturbed_rate
#print axioms Kasumi.FreeBoundary.Traction.quadratic_smooth
#print axioms Kasumi.FreeBoundary.Traction.quadratic_rate
#print axioms Kasumi.FreeBoundary.Traction.uniform_quiet
#print axioms Kasumi.FreeBoundary.Traction.quadratic_coefficients
