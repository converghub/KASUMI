import free_flight

/-! Straight particle motion with arbitrary initial velocity. The test on
the velocity gradient uses the three invariants of the characteristic
polynomial. It requires no condition on the directions of flight. -/
noncomputable section
namespace Kasumi.FreeBoundary
open Coupled hiding elastic
open Set MeasureTheory

def coast (v : Vec → Vec) : Motion := ⟨fun t x => x + t • v x,fun _ => v⟩

def minorSum (A : Mat) : ℝ :=
  A 0 0 * A 1 1 - A 0 1 * A 1 0 + A 0 0 * A 2 2 - A 0 2 * A 2 0 +
    A 1 1 * A 2 2 - A 1 2 * A 2 1

def Spectrum (A : Mat) (c : ℝ) : Prop :=
  trace A = 3*c ∧ minorSum A = 3*c^2 ∧ jac A = c^3

def Compatible (v : Vec → Vec) (b : Body) (c : ℝ) : Prop :=
  (∀ᵐ x ∂b.vol, Spectrum (spatial v x) c) ∧
  (∀ᵐ x ∂b.shear, spatial v x = c • eye)

theorem coast_gradient {v : Vec → Vec} (hv : ContDiff ℝ 1 v) (s : ℝ) (x : Vec) :
    (coast v).F s x = eye + s • spatial v x := by
  have he := (hasFDerivAt_id (𝕜 := ℝ) x).add
    ((hv.differentiable le_rfl x).hasFDerivAt.const_smul s)
  funext i j
  change fderiv ℝ (fun y : Vec => id y + s • v y) x (Pi.single j 1) i = _
  rw [he.fderiv]
  simp [eye,spatial,Pi.single_apply,eq_comm]

end Kasumi.FreeBoundary
end
#print axioms Kasumi.FreeBoundary.coast_gradient
