import ImpactCylinderRimLaws

/-! A small shock-profile variation supported below height −1. It leaves
the incoming sound speed and both curl traces at the sample height fixed. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

open Control
open scoped Topology

def switchOn (y : ℝ) := Real.smoothTransition (-1-y)
def amplitudeChange (t : ℝ) (y : ℝ) := 1 + t * switchOn y

theorem varies_smooth (t : ℝ) : ContDiff ℝ 2 (amplitudeChange t) := by
  have hs : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
  exact contDiff_const.add (contDiff_const.mul (hs.comp (contDiff_const.sub contDiff_id)))

theorem varies_positive {t : ℝ} (ht : -1 < t) (y : ℝ) : 0 < amplitudeChange t y := by
  have hn : 0 ≤ switchOn y := Real.smoothTransition.nonneg _
  have hu : switchOn y ≤ 1 := Real.smoothTransition.le_one _
  rw [amplitudeChange]
  by_cases h : 0 ≤ t
  · exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg h hn)
  linarith [mul_le_mul_of_nonpos_left hu (le_of_not_ge h)]

def varied (t : ℝ) (ht : -1 < t) : Profile :=
  ⟨fun y => f.u y * amplitudeChange t y,f.smooth.mul (varies_smooth t),
    fun y => mul_pos (f.pos y) (varies_positive ht y)⟩

theorem unchanged {t : ℝ} (ht : -1 < t) :
    (varied f t ht).u =ᶠ[𝓝 (-1/2)] f.u := by
  filter_upwards [eventually_gt_nhds (show (-1:ℝ) < -1/2 by norm_num)] with y hy
  simp [varied,amplitudeChange,switchOn,
    Real.smoothTransition.zero_of_nonpos (show -1-y ≤ 0 by linarith)]

def frontSlope (y : Vec) :=
  2 * Crossing.heatFactor r.p * f.u (y 1) * switchOn (y 1)

def driftFront (T a b : ℝ) :=
  area (shock r.D) (frontSlope r f) (lensTest rectangular c T a b)

theorem front_nice : Nice (frontSlope r f) := by
  have h : Continuous switchOn := Real.smoothTransition.continuous.comp (continuous_const.sub continuous_id)
  exact nice ((continuous_const.mul (f.smooth.continuous.comp (continuous_apply _))).mul
    (h.comp (continuous_apply _)))

theorem front_variation (t : ℝ) (ht : -1 < t) (y : Vec) :
    2*(Rail.wave r (varied f t ht) (face (shock r.D) y)).shock =
      2*(Rail.wave r f (face (shock r.D) y)).shock + t*frontSlope r f y := by
  rw [Curved.shock_face]
  simp only [Rail.wave,frontSlope]
  split
  · simp [Curved.waveRate,Flow.physical,Crossing.heat_formula,varied,amplitudeChange]
    ring
  rename_i hn
  have hy : 0 < y 1 := not_le.mp hn
  simp [switchOn,Real.smoothTransition.zero_of_nonpos (show -1-y 1 ≤ 0 by linarith)]

variable {r} {T a b : ℝ}

theorem slope_positive (hD : r.D = 0) (h : a < b) (hT : 0 < T) :
    0 < driftFront r f c T a b := by
  let g := shock r.D
  let φ := lensTest rectangular c T a b
  have hi : Integrable (fun y => frontSlope r f y * φ (face g y)) volume :=
    area_able g (front_nice r f) (unit_nice _) (unit_compact (lens_compact _ _))
  have hu (y : Vec) : 0 ≤ frontSlope r f y :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Crossing.factor_pos r.p).le)
      (f.pos _).le) (Real.smoothTransition.nonneg _)
  have hn (y : Vec) : 0 ≤ frontSlope r f y * φ (face g y) := mul_nonneg (hu y) (unit_nonneg _ _)
  apply (integral_pos_iff_support_of_nonneg hn hi).mpr
  let z : Vec := ![T/2,-2,(a+b)/2]
  have hz : face g z ∈ cell (slab 0 T (lensWalls rectangular c a b)) := by
    rw [lens_mem]
    simp [g,Curved.shock_face,hD,z,rectangular]
    all_goals repeat' constructor
    all_goals linarith [c.radius]
  apply Measure.measure_pos_of_mem_nhds volume (x := z)
  filter_upwards [(face_cont g).continuousAt.eventually ((cell_open _).eventually_mem hz),
    (continuous_apply (π := fun _ : Axis => ℝ) 1).continuousAt.eventually
      (eventually_lt_nhds (show z 1 < -1 by change (-2:ℝ) < -1; norm_num))] with y hy h₁
  have hv : 0 < switchOn (y 1) := Real.smoothTransition.pos_of_pos (sub_pos.mpr h₁)
  change frontSlope r f y * φ (face g y) ≠ 0
  rw [show φ (face g y) = 1 from indicator_of_mem hy (fun _ => (1:ℝ)),mul_one]
  exact (mul_pos (mul_pos (mul_pos zero_lt_two (Crossing.factor_pos _)) (f.pos _)) hv).ne'

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.varies_smooth
#print axioms Kasumi.Impact.Atlas.Cylinder.varies_positive
#print axioms Kasumi.Impact.Atlas.Cylinder.unchanged
#print axioms Kasumi.Impact.Atlas.Cylinder.front_nice
#print axioms Kasumi.Impact.Atlas.Cylinder.front_variation
#print axioms Kasumi.Impact.Atlas.Cylinder.slope_positive
