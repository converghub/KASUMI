import ImpactArcProfilePrimitive

/-! Coordinates in the section are (z,y), in that order. The product measure is
pushed through the true semicircular boundary, without replacing it by cells. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

variable (p : Shape) (R : ℝ)

def lowerY := -2 - R
def left := -R - 3/2
def strip := Ioc (-(R/2)) (R/2) ×ˢ Ioc (lowerY R) 0
def under := {q : ℝ × ℝ | q.2 ≤ Cylinder.height R q.1}

def reading (U : Set (ℝ × ℝ)) (f : ℝ → ℝ) :=
  ∫ q in U, f q.2 ∂(volume.prod volume)

theorem strip_measurable : MeasurableSet (strip R) := measurableSet_Ioc.prod measurableSet_Ioc

variable {R} (hR : 0 < R)

include hR

theorem under_measurable : MeasurableSet (under R) :=
  (isClosed_le continuous_snd ((Cylinder.height_smooth R hR).continuous.comp continuous_fst)).measurableSet

theorem lo_lt : lowerY R < 0 := by unfold lowerY; linarith

omit hR in
theorem strip_integrable {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn (fun q : ℝ × ℝ => f q.2) (strip R) (volume.prod volume) := by
  have hn : Continuous (fun q : ℝ × ℝ => f q.2) := hf.comp continuous_snd
  exact (hn.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem full_strip {f : ℝ → ℝ} (hf : Continuous f) :
    reading (strip R) f = R * ∫ y in lowerY R..0, f y := by
  rw [reading,strip,setIntegral_prod _ (strip_integrable (R := R) hf)]
  change (∫ _ in Ioc (-(R/2)) (R/2), ∫ y in Ioc (lowerY R) 0, f y) = _
  rw [←intervalIntegral.integral_of_le (by linarith : -(R/2) ≤ R/2),
    ←intervalIntegral.integral_of_le (lo_lt hR).le,intervalIntegral.integral_const,
    smul_eq_mul]
  ring

theorem lower_lt (z : ℝ) (hz : z ∈ Ioc (-(R/2)) (R/2)) :
    lowerY R < Cylinder.height R z := by
  have hz' := (abs_le.mpr ⟨hz.1.le,hz.2⟩)
  have hw := sq_le_sq.mpr (show |z| ≤ |R/2| from hz'.trans (le_abs_self _))
  have hv : Cylinder.radicand R z ≤ R^2 := by
    rw [Cylinder.radicand,Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))]
    nlinarith [sq_nonneg z]
  have hh := Real.sqrt_le_iff.mpr ⟨hR.le,hv⟩
  rw [Cylinder.height,lowerY]
  linarith

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.strip_measurable
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.under_measurable
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.lo_lt
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.strip_integrable
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.full_strip
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.lower_lt
