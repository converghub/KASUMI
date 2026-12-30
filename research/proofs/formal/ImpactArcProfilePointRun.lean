import ImpactArcProfilePointDen

/-! The section arithmetic hypotheses are realized simultaneously for the
real-endpoint model, with its integer grids and finite series still in use. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

variable (p : Shape) {R N : ℝ} (hR : 0 < R) (hN : 1 < N) (b : ℕ)

include hN

theorem radicand_positive (R : ℝ) : 0 < (pointRun p R N b).radicand.lo := by
  let q := pointRun p R N b
  change 0 < (bandMul exactOutward (exactBand 4) q.k2).lo - (bandSq exactOutward q.slope).hi
  rw [atom_left _ (square_order p R hN b) (by norm_num),point_slope p R hN b,atom_sq]
  exact discriminant_rounded p R hN b

theorem point_shifted (R : ℝ) : Shifted (pointRun p R N b) := by
  have hh := radicand_positive p hN b R
  exact ⟨hh.le,Real.sqrt_pos.mpr hh,num_positive p R hN b (left R),num_positive p R hN b _⟩

include hR

theorem point_basic : Basic (pointRun p R N b) := by
  let q := pointRun p R N b
  refine ⟨zero_lt_one.trans hN,?_,?_,?_,den_positive p R hN b (R+1/2),?_,
    point_parameter p R hN b hR.le,den_positive p R hN b (left R),den_positive p R hN b _⟩
  · change 0 < (bandMul exactOutward (exactBand 2) (exactBand p.ε)).lo
    rw [atom_mul]
    exact mul_pos (by norm_num) p.pos
  · change 0 < (bandMul exactOutward (exactBand 2) q.K).lo
    rw [point_K p R hN b,atom_mul]
    exact mul_pos (by norm_num) (K_pos p)
  · change 0 < (bandMul exactOutward (exactBand 2) q.k2).lo
    rw [atom_left _ (square_order p R hN b) (by norm_num)]
    exact mul_pos (by norm_num) (k2_positive p R hN b)
  · change 0 ≤ (bandDiv exactOutward
      (bandMul exactOutward q.k2 (bandSq exactOutward (exactBand R))) q.base).lo
    rw [atom_sq]
    exact point_parameter p R hN b (sq_nonneg R)

theorem point_evaluates : Evaluates (pointRun p R N b) :=
  ⟨point_basic p hR hN b,fun _ => point_shifted p hN b R⟩

theorem point_enclosure : SectionHolds (pointRun p R N b) p R :=
  section_enclosure (point_evaluates p hR hN b) (point_selection p R hN b hR)

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.radicand_positive
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.point_shifted
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.point_basic
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.point_evaluates
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.point_enclosure
