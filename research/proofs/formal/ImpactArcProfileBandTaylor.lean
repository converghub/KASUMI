import ImpactArcProfileBandProduct

/-! Loop invariants of the interval arctangent. We track signed powers and
the finite sum independently, including every projection to the integer grid. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

variable (o : Outward) (S : ℤ)

def halfBand (z : Band) :=
  bandGrid S (bandDiv o z (bandPlus o (exactBand 1)
    (o.sqrtOf (bandPlus o (exactBand 1) (bandSq o z)))))

def reduceBand (z : Band) :=
  halfBand o S (halfBand o S (halfBand o S z))

def iterateBand (z : Band) : ℕ → Band × Band
  | 0 => (z,exactBand 0)
  | n+1 =>
    let q := iterateBand z n
    (bandGrid S (bandMul o (bandNeg q.1) (bandSq o z)),
      bandPlus o q.2 (bandDiv o q.1 (exactBand (2*n+1:ℝ))))

variable {S} (hS : 0 < S) {z : Band} {x : ℝ}
include hS

theorem half_band (hz : Holds z x) : Holds (halfBand o S z) (reduce x) := by
  have hs : 0 < (bandPlus o (exactBand 1) (bandSq o z)).lo :=
    o.onePos (le_add_of_nonneg_right (square_floor o _))
  have hh := o.sqrtLaw (plus_band o (point_band 1) (square_band o hz)) hs.le
  exact grid_band hS (div_band o hz (plus_band o (point_band 1) hh)
    (o.onePos (le_add_of_nonneg_right (o.sqrtSign _))))

theorem reduce_band (hz : Holds z x) : Holds (reduceBand o S z) (reduced x) :=
  half_band o hS (half_band o hS (half_band o hS hz))

theorem iterate_band (hz : Holds z x) (n : ℕ) :
    Holds (iterateBand o S z n).1 (power n x) ∧
    Holds (iterateBand o S z n).2 (atanPoly n x) := by
  induction n with
  | zero =>
    rw [power_start,atanPoly,Finset.range_zero,Finset.sum_empty]
    exact ⟨hz,point_band 0⟩
  | succ n ih =>
    rw [iterateBand,power_step,atanPoly,Finset.sum_range_succ]
    exact ⟨grid_band hS (mul_band o (neg_band ih.1) (square_band o hz)),
      plus_band o ih.2 (div_band o ih.1 (point_band (2*n+1:ℝ)) (by
        change 0 < (2*n+1:ℝ)
        positivity))⟩

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.half_band
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.reduce_band
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.iterate_band
