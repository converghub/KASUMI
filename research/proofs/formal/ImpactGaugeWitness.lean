import ImpactGaugeEnds

/-! Exact instances of compression, release, and excluded calibration
endpoints. The repeated receiver has four times the density of the first.
The release instance is at an *included* right endpoint and has an
irrational piston speed but rational normalized speed ratios. -/
noncomputable section
namespace Kasumi.Impact.Gauge
open Echo

def calibration : Shot := ⟨2,1,4,8,3,1,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
def firstLoad : Load := ⟨36,45/4,by norm_num,by norm_num⟩
def repeatLoad : Load := ⟨144,45,by norm_num,by norm_num⟩

theorem example_exponent : (3/2:ℝ) ∈ calibration.allowed := by
  norm_num [Shot.allowed,Shot.G,calibration]

def exampleGas := calibration.material (3/2) example_exponent

theorem example_fits : Fits calibration exampleGas := Shot.fits example_exponent

theorem compression_examples :
    (incident calibration exampleGas).star firstLoad = 33/5 ∧
    (incident calibration exampleGas).star repeatLoad = 141/16 := by
  constructor
  · apply (compression_pressure example_fits firstLoad
      (show calibration.d ≤ 33/5 by norm_num [calibration])).2.2.mpr
    change key calibration firstLoad (33/5) (3/2) = 0
    norm_num [key,compressionKey,discriminant,gap,pistonSq,loadSq,compressSq,impedanceSq,
      stiffDensity,Shot.r,calibration,firstLoad]
  · apply (compression_pressure example_fits repeatLoad
      (show calibration.d ≤ 141/16 by norm_num [calibration])).2.2.mpr
    change key calibration repeatLoad (141/16) (3/2) = 0
    norm_num [key,compressionKey,discriminant,gap,pistonSq,loadSq,compressSq,impedanceSq,
      stiffDensity,Shot.r,calibration,repeatLoad]

/-- Every nonzero perturbation of the second exact reading is impossible. -/
theorem exact_repeat (g y : ℝ) :
    compatible calibration (constraints firstLoad (33/5) (33/5) 0 ++
      constraints repeatLoad y y 0) g ↔ g = 3/2 ∧ y = 141/16 := by
  rw [two_gauges]
  simp only [abs_nonpos_iff,sub_eq_zero]
  constructor
  · rintro ⟨a,ha,rfl,h₁,h₂⟩
    have hx : calibration.d < 33/5 := by norm_num [calibration]
    have hp := calibration.rise.trans hx
    have e := (margin_strict firstLoad hx).injOn ha.allowed.1.le example_fits.allowed.1.le
      (((pressure_eq_iff ha firstLoad hp).mp h₁).trans
        ((pressure_eq_iff example_fits firstLoad hp).mp compression_examples.1).symm)
    rw [ha.unique example_fits e] at h₂
    exact ⟨e,h₂.symm.trans compression_examples.2⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨exampleGas,example_fits,rfl,compression_examples⟩

def oneLoad : Load := ⟨16,4,by norm_num,by norm_num⟩
def dryShot : Shot := ⟨2,0,4,8,3,1,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
def dryLoad : Load := ⟨28,6,by norm_num,by norm_num⟩

theorem forbidden_one {a : Fluid} (ha : Fits calibration a) :
    5 < (incident calibration a).star oneLoad := by
  apply endpoint_one (by norm_num [calibration]) _ ha
  norm_num [key,compressionKey,discriminant,gap,pistonSq,loadSq,compressSq,impedanceSq,
    stiffDensity,Shot.r,calibration,oneLoad]

theorem forbidden_cap : ¬∃ a, Fits dryShot a ∧ 6 ≤ (incident dryShot a).star dryLoad := by
  have hx : dryShot.d < 6 := by norm_num [dryShot]
  have h : key dryShot dryLoad 6 dryShot.G = 0 := by
    norm_num [key,compressionKey,discriminant,gap,pistonSq,loadSq,compressSq,impedanceSq,
      stiffDensity,Shot.r,Shot.G,dryShot,dryLoad]
  rw [endpoint_cap hx h]
  exact lt_irrefl _

def releaseShot : Shot := ⟨3,1,5,13,3,1,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
def releaseLoad : Load := ⟨93639/131072,1911/4096,by norm_num,by norm_num⟩

theorem release_cap : releaseShot.G = 3 ∧ (3:ℝ) ∈ releaseShot.allowed := by
  norm_num [Shot.allowed,Shot.G,releaseShot]

theorem normalized_target : releaseTarget releaseShot releaseLoad (49/32) 3 = 3/4 := by
  have ha : pistonSq releaseShot / soundSq releaseShot 3 = (5/12:ℝ)^2 := by
    norm_num [pistonSq,soundSq,ref,stiffDensity,Shot.r,releaseShot]
  have hb : loadSq releaseLoad (49/32) / soundSq releaseShot 3 = (2/3:ℝ)^2 := by
    norm_num [loadSq,soundSq,ref,stiffDensity,Shot.r,releaseShot,releaseLoad]
  rw [releaseTarget,ha,hb,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 5/12),
    Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2/3)]
  norm_num

theorem release_example :
    (incident releaseShot (releaseShot.material 3 release_cap.2)).star releaseLoad = 49/32 := by
  have hx : (49/32:ℝ) < releaseShot.d := by norm_num [releaseShot]
  apply (exact_release (Shot.fits release_cap.2) releaseLoad (by norm_num) hx
    (m := 1) (n := 3) (by decide) (by change exponent 3 * _ = _; norm_num [exponent])).mpr
  change 0 < releaseTarget releaseShot releaseLoad (49/32) 3 ∧
    releaseTarget releaseShot releaseLoad (49/32) 3 ^ (3:ℕ) =
      ratio releaseShot (49/32) 3 ^ (1:ℕ)
  rw [normalized_target]
  norm_num [ratio,ref,releaseShot]

end Kasumi.Impact.Gauge
#print axioms Kasumi.Impact.Gauge.example_exponent
#print axioms Kasumi.Impact.Gauge.example_fits
#print axioms Kasumi.Impact.Gauge.compression_examples
#print axioms Kasumi.Impact.Gauge.exact_repeat
#print axioms Kasumi.Impact.Gauge.forbidden_one
#print axioms Kasumi.Impact.Gauge.forbidden_cap
#print axioms Kasumi.Impact.Gauge.release_cap
#print axioms Kasumi.Impact.Gauge.normalized_target
#print axioms Kasumi.Impact.Gauge.release_example
