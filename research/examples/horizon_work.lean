import horizon_energy

/-! Local comparison laws along the observed motion and the spatial
derivative of the comparison velocity, with the product time direction removed. -/
noncomputable section
namespace Kasumi.FreeBoundary.Horizon
open Coupled hiding elastic
open MeasureTheory Set Traction

def kineticError (m : Motion) (b : Body) (W : ℝ × Vec → Vec) (t : ℝ) :=
  ∫ x, sq (m.vel t x - W (t,m.pos t x)) ∂b.mass

structure Laws (m : Motion) (b : Body) (c : ℝ) (W : ℝ × Vec → Vec) (t : ℝ) : Prop where
  pressure : ∀ x ∈ b.region, trace (spatial (fun y => W (t,y)) (m.pos t x)) = 3*rate c t
  solid : ∀ x ∈ b.solid, spatial (fun y => W (t,y)) (m.pos t x) = rate c t • eye
  path : ∀ x ∈ b.region, fderiv ℝ W (t,m.pos t x) (1,W (t,m.pos t x)) = 0

def normD (W : ℝ × Vec → Vec) (q : ℝ × Vec) : ℝ :=
  6 * ‖(fderiv ℝ W q).comp (ContinuousLinearMap.inr ℝ ℝ Vec)‖

theorem normD_cont {W : ℝ × Vec → Vec} (hw : ContDiff ℝ 1 W) : Continuous (normD W) :=
  continuous_const.mul ((hw.continuous_fderiv le_rfl).clm_comp continuous_const).norm

end Kasumi.FreeBoundary.Horizon
end
#print axioms Kasumi.FreeBoundary.Horizon.normD_cont
