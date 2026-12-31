import ImpactCylinderRimRamp

/-! Finite-width cubic transitions. All width and centre parameters are in the same transverse coordinates as the sliding pair. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface


def start (h c : ℝ) := c-h/2
def finish (h c : ℝ) := c+h/2
def phase (h c y : ℝ) := (y-start h c)/h
def step (h c y : ℝ) := rise (phase h c y)
def cube (h c : ℝ) := c^3+3*c*h^2/20

variable {h c y : ℝ}

theorem smooth (h c : ℝ) : ContDiff ℝ 1 (step h c) :=
  rise_smooth.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem ranged (h c y : ℝ) : step h c y ∈ Icc (0:ℝ) 1 := rise_range _

theorem before (hh : 0 < h) (hy : y ≤ start h c) : step h c y = 0 :=
  rise_before (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) hh.le)

theorem sweep (hh : 0 < h) (c : ℝ) : start h c < finish h c := by
  unfold start finish
  linarith

theorem after (hh : 0 < h) (hy : finish h c ≤ y) : step h c y = 1 := by
  apply rise_after
  apply (le_div_iff₀ hh).mpr
  unfold finish at hy
  unfold start
  linarith

theorem core (hh : 0 < h) (hy : y ∈ uIcc (start h c) (finish h c)) :
    step h c y = cubic (phase h c y) := by
  rw [uIcc_of_le (sweep hh _).le] at hy
  apply rise_core
  refine ⟨div_nonneg (sub_nonneg.mpr hy.1) hh.le,(div_le_iff₀ hh).mpr ?_⟩
  have hu := hy.2
  unfold start
  unfold finish at hu
  linarith

theorem endpoints (hh : 0 < h) (c : ℝ) :
    phase h c (start h c) = 0 ∧ phase h c (finish h c) = 1 := by
  simp only [phase,sub_self,zero_div,true_and,finish,start]
  rw [div_eq_iff hh.ne']
  ring

theorem derivative (h c y : ℝ) : HasDerivAt (phase h c) (1/h) y :=
  ((hasDerivAt_id' y).sub_const _).div_const _

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.smooth
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.ranged
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.before
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.sweep
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.after
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.core
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.endpoints
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.derivative
