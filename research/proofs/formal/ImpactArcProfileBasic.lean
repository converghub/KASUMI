import ImpactArcProfileRequest

/-! A single basic-domain check covers every selection of the input intervals.
The shape and both series parameters are evaluated from the same selection. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

variable {q : Request} {p : Shape} {R : ℝ} (hb : Basic q) (hs : Selection q p R)

include hb hs

theorem slope_band : Holds q.slope p.s := by
  obtain ⟨ω,N,hw,hn,he⟩ := hs.physical
  rw [he]
  exact div_band q.o hw hn hb.shock

theorem K_band : Holds q.K (K p) :=
  div_band q.o (plus_band q.o (point_band 1) (square_band q.o (slope_band hb hs)))
    (mul_band q.o (point_band 2) hs.variation) hb.twice

theorem k2_band : Holds q.k2 (K p^2) :=
  grid_band (fixed_pos q.bits) (square_band q.o (K_band hb hs))

theorem minimum_band : Holds q.minimum (1-amplitude p) :=
  sub_band q.o (point_band 1)
    (div_band q.o (absolute_band (slope_band hb hs))
      (mul_band q.o (point_band 2) (K_band hb hs)) hb.doubleK)

theorem double_band : Holds q.doubleSquare (2*K p^2) :=
  mul_band q.o (point_band 2) (k2_band hb hs)

theorem factor_band : Holds q.factor (factor p) :=
  div_band q.o (slope_band hb hs) (double_band hb hs) hb.doubleSquare

theorem den_band {z : Band} {x : ℝ} (hz : Holds z x) : Holds (q.den z) (den p x) :=
  plus_band q.o (point_band 1) (mul_band q.o (k2_band hb hs) (square_band q.o hz))

theorem base_band : Holds q.base (base p R) :=
  den_band hb hs (plus_band q.o hs.radius (point_band (1/2)))

theorem alpha_band : Holds q.alpha (alpha p R) :=
  div_band q.o (mul_band q.o (k2_band hb hs) (square_band q.o hs.radius))
    (base_band hb hs) hb.base

theorem beta_band : Holds q.beta (beta p R) :=
  div_band q.o (mul_band q.o (k2_band hb hs) hs.radius) (base_band hb hs) hb.base

theorem left_log : Holds (q.o.logOf (q.den q.left)) (Real.log (den p (left R))) :=
  q.o.logLaw (den_band hb hs (left_band q hs)) hb.left

theorem right_log :
    Holds (q.o.logOf (q.den (exactBand (1/2)))) (Real.log (den p (1/2))) :=
  q.o.logLaw (den_band hb hs (point_band (1/2))) hb.right

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.slope_band
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.K_band
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.k2_band
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.minimum_band
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.double_band
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.factor_band
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.den_band
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.base_band
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.alpha_band
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.beta_band
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.left_log
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.right_log
