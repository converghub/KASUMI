import ImpactArcProfileBasic
import ImpactArcProfileGridAccuracy

/-! Composition of the transverse mean, endpoint log, area, and phase-weight
calculations, including the gas subtraction. The sign of the curl is unrestricted. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

variable (q : Request)

def Request.root : Band :=
  ⟨moments h (q.bits/2),moments h (q.bits/2) + tail (q.bits/2)⟩

def Request.kernel : Band :=
  ⟨logSide false (fixed q.bits) q.alpha.lo q.beta.lo (q.bits/2),
    logSide true (fixed q.bits) q.alpha.hi q.beta.hi (q.bits/2)⟩

def Request.area := bandMul q.o q.radius (bandPlus q.o (exactBand 2) q.radius)

def Request.lowerArea := bandMul q.o q.radius
  (bandPlus q.o (exactBand 1) (bandMul q.o q.radius q.root))

def Request.scaled := bandMul q.o q.radius q.factor

def Request.weight := bandPlus q.o q.area (bandMul q.o q.scaled
  (bandSub q.o (q.o.logOf (q.den q.left)) (q.o.logOf (q.den (exactBand (1/2))))))

def Request.lower := bandPlus q.o q.lowerArea (bandMul q.o q.scaled
  (bandPlus q.o (bandSub q.o (q.o.logOf (q.den q.left)) (q.o.logOf q.base)) q.kernel))

def Request.gas := bandSub q.o q.weight q.lower

theorem root_band : Holds q.root (mean root) := root_bounds _

variable {q} {p : Shape} {R : ℝ} (hb : Basic q) (hs : Selection q p R)

include hs

theorem area_band : Holds q.area (R*(2+R)) :=
  mul_band q.o hs.radius (plus_band q.o (point_band 2) hs.radius)

theorem lower_area_band : Holds q.lowerArea (lowerArea R) :=
  mul_band q.o hs.radius (plus_band q.o (point_band 1)
    (mul_band q.o hs.radius (root_band q)))

include hb

theorem kernel_band : Holds q.kernel (mean (kernel (alpha p R) (beta p R))) := by
  obtain ⟨ha,hz⟩ := alpha_band hb hs
  obtain ⟨he,hw⟩ := beta_band hb hs
  obtain ⟨hu,hv,_⟩ := simplex p hs.positive
  exact log_enclosure (q.bits/2) p hs.positive (fixed_pos q.bits)
    ⟨hb.alpha,hu.le,ha⟩ ⟨hb.beta,hv.le,he⟩
    ⟨hu.le.trans hz,hu.le,hz⟩ ⟨hv.le.trans hw,hv.le,hw⟩

theorem scaled_band : Holds q.scaled (R*factor p) :=
  mul_band q.o hs.radius (factor_band hb hs)

theorem weight_band : Holds q.weight (reading (strip R) (sound p)) := by
  rw [full_weight p hs.positive]
  exact plus_band q.o (area_band hs) (mul_band q.o (scaled_band hb hs)
    (sub_band q.o (left_log hb hs) (right_log hb hs)))

theorem lower_band : Holds q.lower (reading (lower R) (sound p)) := by
  rw [lower_weight p hs.positive,lowerWeight]
  exact plus_band q.o (lower_area_band hs) (mul_band q.o (scaled_band hb hs)
    (plus_band q.o (sub_band q.o (left_log hb hs)
      (q.o.logLaw (base_band hb hs) hb.base)) (kernel_band hb hs)))

theorem gas_band : Holds q.gas (reading (above R) (sound p)) := by
  rw [partition hs.positive (smooth p).continuous]
  exact sub_band q.o (weight_band hb hs) (lower_band hb hs)

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.root_band
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.area_band
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.lower_area_band
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.kernel_band
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.scaled_band
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.weight_band
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.lower_band
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.gas_band
