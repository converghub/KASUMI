import ImpactArcProfileBandTaylor
import ImpactArcProfileGridBits

/-! Sound interval arctangent for all real arguments, integer scales and loop
depths. Rounded intervals themselves need never be inside (-1/5,1/5). -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

def deviationBand (v : Band) (n : ℕ) : Band :=
  let e := bandAbsHi v / (2*n+1:ℝ)
  ⟨-e,e⟩

variable (o : Outward)

def bandAtan (S : ℤ) (n : ℕ) (z : Band) :=
  let q := iterateBand o S (reduceBand o S z) n
  bandMul o (exactBand 8) (bandPlus o q.2 (deviationBand q.1 n))

theorem deviation_band {v : Band} {n : ℕ} {x : ℝ}
    (hv : Holds v (power n x)) :
    Holds (deviationBand v n) (Real.arctan x-atanPoly n x) :=
  abs_le.mp ((atan_bound n x).trans (div_le_div_of_nonneg_right (abs_band hv) (by positivity)))

theorem atan_band {S : ℤ} (hS : 0 < S) (n : ℕ) {z : Band} {x : ℝ} (hz : Holds z x) :
    Holds (bandAtan o S n z) (Real.arctan x) := by
  obtain ⟨hp,ha⟩ := iterate_band o hS (reduce_band o hS hz) n
  have ht := plus_band o ha (deviation_band hp)
  rw [add_sub_cancel] at ht
  rw [reduced_atan]
  exact mul_band o (point_band 8) ht

def atanAt (b : ℕ) (z : Band) := bandAtan o (fixed b) (b/4+2) z

theorem atan_at (b : ℕ) {z : Band} {x : ℝ} (hz : Holds z x) :
    Holds (atanAt o b z) (Real.arctan x) :=
  atan_band o (fixed_pos b) _ hz

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.deviation_band
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.atan_band
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.atan_at
