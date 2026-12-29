import ImpactArcProfileSection

/-! The zero-slope shortcut needs no reciprocal-domain checks. In the other
branch the radicand and the two log endpoints are checked separately. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

variable (q : Request)

def Request.zero : Prop := q.slope.lo = 0 ∧ q.slope.hi = 0

def Request.radicand := bandSub q.o (bandMul q.o (exactBand 4) q.k2) (bandSq q.o q.slope)

def Request.scale := q.o.sqrtOf q.radicand

def Request.zeta (z : Band) := bandGrid (fixed q.bits)
  (bandDiv q.o (bandSub q.o (bandMul q.o q.doubleSquare z) q.slope) q.scale)

def Request.num (z : Band) := bandSub q.o (q.den z) (bandMul q.o q.slope z)

def Request.correction (z : Band) :=
  bandPlus q.o (q.o.logOf (q.num z))
    (bandMul q.o (bandDiv q.o (bandMul q.o (exactBand 2) q.slope) q.scale)
      (atanAt q.o q.bits (q.zeta z)))

open Classical in
def Request.inverse :=
  if q.zero then q.area else bandPlus q.o q.area
    (bandMul q.o q.scaled (bandSub q.o
      (q.correction (exactBand (1/2))) (q.correction q.left)))

structure Shifted (q : Request) : Prop where
  radicand : 0 ≤ q.radicand.lo
  denominator : 0 < q.scale.lo
  left : 0 < (q.num q.left).lo
  right : 0 < (q.num (exactBand (1/2))).lo

variable {q} {p : Shape} {R : ℝ} (hb : Basic q) (hs : Selection q p R)
variable (hd : Shifted q)

include hb hs

theorem slope_zero (hz : q.zero) : p.s = 0 :=
  let ha := slope_band hb hs
  le_antisymm (ha.2.trans_eq hz.2) (hz.1.ge.trans ha.1)

include hd in
theorem scale_band : Holds q.scale (scale p) :=
  q.o.sqrtLaw (sub_band q.o (mul_band q.o (point_band 4) (k2_band hb hs))
    (square_band q.o (slope_band hb hs))) hd.radicand

include hd in
theorem correction_band {z : Band} {x : ℝ} (hz : Holds z x) (hn : 0 < (q.num z).lo) :
    Holds (q.correction z) (correction p x) := by
  have hm := slope_band hb hs
  have hu := scale_band hb hs hd
  have ha : Holds (q.zeta z) (zeta p x) := grid_band (fixed_pos q.bits)
    (div_band q.o (sub_band q.o (mul_band q.o (double_band hb hs) hz) hm) hu hd.denominator)
  exact plus_band q.o (q.o.logLaw
    (sub_band q.o (den_band hb hs hz) (mul_band q.o hm hz)) hn)
    (mul_band q.o (div_band q.o (mul_band q.o (point_band 2) hm) hu hd.denominator)
      (atan_at q.o q.bits ha))

theorem inverse_band (hp : ¬q.zero → Shifted q) :
    Holds q.inverse (reading (strip R) (fun y => (sound p y)⁻¹)) := by
  rw [full_inverse p hs.positive,Request.inverse]
  split
  · rename_i hz
    simp only [factor,slope_zero hb hs hz,zero_div,mul_zero,zero_mul,add_zero]
    exact area_band hs
  · rename_i hn
    have ha := hp hn
    exact plus_band q.o (area_band hs) (mul_band q.o (scaled_band hb hs)
      (sub_band q.o (correction_band hb hs ha (point_band (1/2)) ha.right)
        (correction_band hb hs ha (left_band q hs) ha.left)))

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.slope_zero
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.scale_band
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.correction_band
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.inverse_band
