import ImpactArcProfileAtoms

/-! Concrete point requests exist for every positive radius, admissible
profile, shock Mach number and natural bit count. The grid for K² is retained. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

def pointRun (p : Shape) (R N : ℝ) (b : ℕ) : Request :=
  ⟨exactOutward,b,exactBand R,exactBand N,exactBand (p.s*N),exactBand p.ε⟩

variable (p : Shape) (R : ℝ) {N : ℝ} (hN : 1 < N) (b : ℕ)

include hN

theorem point_selection (hR : 0 < R) : Selection (pointRun p R N b) p R :=
  ⟨hR,point_band _,⟨p.s*N,N,point_band _,point_band _,
    (mul_div_cancel_right₀ p.s (zero_lt_one.trans hN).ne').symm⟩,point_band _⟩

theorem point_slope : (pointRun p R N b).slope = exactBand p.s := by
  change bandDiv exactOutward (exactBand (p.s*N)) (exactBand N) = _
  rw [atom_div,mul_div_cancel_right₀ _ (zero_lt_one.trans hN).ne']

theorem point_K : (pointRun p R N b).K = exactBand (K p) := by
  rw [Request.K,point_slope p R hN b,Request.twice]
  simp only [pointRun,atom_add,atom_mul,atom_div,atom_sq,K]

theorem point_square :
    (pointRun p R N b).k2 = bandGrid (fixed b) (exactBand (K p^2)) := by
  rw [Request.k2,point_K p R hN b]
  simp only [pointRun,atom_sq]

theorem square_valid : Holds (pointRun p R N b).k2 (K p^2) := by
  rw [point_square p R hN b]
  exact grid_band (fixed_pos b) (point_band _)

theorem square_order :
    (pointRun p R N b).k2.lo ≤ (pointRun p R N b).k2.hi :=
  let hh := square_valid p R hN b
  hh.1.trans hh.2

theorem discriminant_rounded : 0 < 4*(pointRun p R N b).k2.lo-p.s^2 := by
  have hu : 1 < (scale p)^2 := by nlinarith only [unit_scale p]
  rw [scale_sq] at hu
  rw [point_square p R hN b]
  linarith only [hu,fixed_floor (K p^2) b]

theorem k2_positive : 0 < (pointRun p R N b).k2.lo := by
  linarith only [discriminant_rounded p R hN b,sq_nonneg p.s]

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.point_selection
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.point_slope
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.point_K
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.point_square
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.square_valid
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.square_order
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.discriminant_rounded
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.k2_positive
