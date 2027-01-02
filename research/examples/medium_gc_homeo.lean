import medium_map
import medium_gc_homeo_topology
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Global
open Coupled Set Filter
open scoped RealInnerProductSpace Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def Anchored (L : Kernel H) (b : Body) : Prop :=
  ∀ q : H, ∀ x ∉ b.region, place L q x = x

theorem place_smooth (L : Kernel H) (q : H) : ContDiff ℝ 2 (place L q) :=
  contDiff_id.add (contDiff_pi.mpr fun i => (L.smooth i).inner ℝ contDiff_const)

theorem place_det (L : Kernel H) (q : H) (x : Vec) :
    (fderiv ℝ (place L q) x).det = vol L q x := by
  rw [vol,← spatial_place]
  exact Evolve.Solid.det_gradient (fun _ => place L q) 0 x

end Kasumi.FreeBoundary.Medium.Global
end
#print axioms Kasumi.FreeBoundary.Medium.Global.place_smooth
#print axioms Kasumi.FreeBoundary.Medium.Global.place_det
