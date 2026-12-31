import ImpactArcProfileBandAtan

/-! Input intervals and elementary expressions of the section solver. Each
selection describes one physical state enclosed by the same request. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

structure Request where
  o : Outward
  bits : ℕ
  radius : Band
  shock : Band
  curl : Band
  variation : Band

structure Selection (q : Request) (p : Shape) (R : ℝ) : Prop where
  positive : 0 < R
  radius : Holds q.radius R
  physical : ∃ ω N, Holds q.curl ω ∧ Holds q.shock N ∧ p.s = ω/N
  variation : Holds q.variation p.ε

variable (q : Request)

def Request.slope := bandDiv q.o q.curl q.shock
def Request.twice := bandMul q.o (exactBand 2) q.variation
def Request.K := bandDiv q.o
  (bandPlus q.o (exactBand 1) (bandSq q.o q.slope)) q.twice
def Request.k2 := bandGrid (fixed q.bits) (bandSq q.o q.K)
def Request.doubleK := bandMul q.o (exactBand 2) q.K
def Request.doubleSquare := bandMul q.o (exactBand 2) q.k2
def Request.factor := bandDiv q.o q.slope q.doubleSquare
def Request.left := bandSub q.o (bandNeg q.radius) (exactBand (3/2))
def Request.den (z : Band) := bandPlus q.o (exactBand 1)
  (bandMul q.o q.k2 (bandSq q.o z))
def Request.base := q.den (bandPlus q.o q.radius (exactBand (1/2)))
def Request.alpha := bandDiv q.o (bandMul q.o q.k2 (bandSq q.o q.radius)) q.base
def Request.beta := bandDiv q.o (bandMul q.o q.k2 q.radius) q.base

def absBand (z : Band) : Band :=
  if 0 ≤ z.lo then z else if z.hi ≤ 0 then bandNeg z else ⟨0,bandAbsHi z⟩

def Request.minimum := bandSub q.o (exactBand 1) (bandDiv q.o (absBand q.slope) q.doubleK)

theorem absolute_band {z : Band} {x : ℝ} (hz : Holds z x) :
    Holds (absBand z) |x| := by
  unfold absBand
  split
  · rename_i h
    rwa [abs_of_nonneg (h.trans hz.1)]
  · split
    · rename_i h
      rw [abs_of_nonpos (hz.2.trans h)]
      exact neg_band hz
    · exact ⟨abs_nonneg _,abs_band hz⟩

structure Basic (q : Request) : Prop where
  shock : 0 < q.shock.lo
  twice : 0 < q.twice.lo
  doubleK : 0 < q.doubleK.lo
  doubleSquare : 0 < q.doubleSquare.lo
  base : 0 < q.base.lo
  alpha : 0 ≤ q.alpha.lo
  beta : 0 ≤ q.beta.lo
  left : 0 < (q.den q.left).lo
  right : 0 < (q.den (exactBand (1/2))).lo

theorem left_band {p : Shape} {R : ℝ} (hs : Selection q p R) :
    Holds q.left (left R) :=
  sub_band q.o (neg_band hs.radius) (point_band _)

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.absolute_band
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.left_band
