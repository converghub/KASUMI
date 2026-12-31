import ImpactTrackingLensColdEntropy

/-! Integrated entropy jump of each stream on the longitudinal front. The logarithm accounts for the variable thermal label on the two warm layers. -/
noncomputable section
namespace Kasumi.Impact.Atlas.TrackingLens
open Coupled MeasureTheory Set Filter PhaseAffine Control
open Cylinder
open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

open Rail.AppMaterial (tracking)
open Film (sign)
variable (r : Rig) (f : Profile) (c : Arc) (i j : Bool) {T L : ℝ}


theorem cold_cont : Continuous (entropyAir r f) :=
  continuous_const.mul (f.smooth.continuous.inv₀ fun y => (f.pos y).ne')

theorem weight_pos (y : ℝ) (hy : y ≤ 2) : 0 < 4-y+sign i := by
  cases i <;> simp [sign] <;> linarith

theorem warm_cont (b : Bool) {a d : ℝ} (hd : d ≤ 2) :
    ContinuousOn (entropyLayer r i b) (Icc a d) := by
  unfold entropyLayer
  exact continuousOn_const.div (by fun_prop)
    (fun y hy => (weight_pos i y (hy.2.trans hd)).ne')

theorem warm_log (b : Bool) {a d : ℝ} (ha : a ≤ d) (hd : d ≤ 2) :
    (∫ y in a..d, entropyLayer r i b y) =
      (r.material b).production r.o.d * (Real.log (4-a+sign i) - Real.log (4-d+sign i)) := by
  let F := fun y : ℝ => -(r.material b).production r.o.d * Real.log (4-y+sign i)
  have hm (y : ℝ) (hy : y ∈ uIcc a d) : HasDerivAt F (entropyLayer r i b y) y := by
    rw [uIcc_of_le ha] at hy
    have hp := weight_pos i y (hy.2.trans hd)
    apply (((((hasDerivAt_id' y).const_sub 4).add_const (sign i)).log hp.ne').const_mul
      (-(r.material b).production r.o.d)).congr_deriv
    unfold entropyLayer
    ring
  have hc : ContinuousOn (entropyLayer r i b) (uIcc a d) := by
    rw [uIcc_of_le ha]
    exact warm_cont r i b hd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hm hc.intervalIntegrable]
  unfold F
  ring

def entropyShock (r : Rig) (f : Profile) (c : Arc) (i : Bool) (T : ℝ) :=
  let cold := T*r.p.M * inverseWeighted f c * coldJump r
  let warm := T*c.R * (r.material false).production r.o.d
  cold + warm * Real.log ((4+sign i)/(2+sign i))

theorem shock_value (same : r.material true = r.material false) (T : ℝ) :
    T * sectionValue c (entropyAir r f) (entropyAir r f)
      (entropyLayer r i false) (entropyLayer r i true) = entropyShock r f c i T := by
  have h₂ : 0 < 2 + sign i := by cases i <;> norm_num [sign]
  have h₄ : 0 < 4 + sign i := by linarith
  rw [sectionValue,Rail.ArcProfile.partition c.radius (cold_cont r f),sub_add_cancel,
    warm_log r i false zero_le_one one_le_two,warm_log r i true one_le_two le_rfl,
    entropyShock,Real.log_div h₄.ne' h₂.ne',same,show (4:ℝ)-2 = 2 by norm_num]
  simp only [Rail.ArcProfile.reading,entropyAir,integral_const_mul,inverseWeighted]
  ring

theorem flat_mask (hL : 0 < L) (T : ℝ) :
    Control.unit (slab 0 T (tracking r c L)) =
    mask r c (scale hL rectangular) T (-(c.R/2)) (c.R/2) := by
  rw [mask,Control.unit,Control.unit,slab_domain,slab_domain,flat_cell]

theorem entropy_shock (same : r.material true = r.material false)
    (hL : 0 < L) (hT : 0 < T) :
    area (shock r.D) (jump (Rim.entropyCurrent r c i) ∘ Rim.longitudinalFace r f c)
      (Control.unit (slab 0 T (tracking r c L))) = entropyShock r f c i T := by
  rw [flat_mask _ _ hL,← shock_value r f c i same]
  exact moving_cross_section c _ _ hT (cold_cont r f) (cold_cont r f)
    (warm_cont r i false one_le_two) (warm_cont r i true le_rfl) (shock_entropy_trace r f c i)

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.cold_cont
#print axioms Kasumi.Impact.Atlas.TrackingLens.weight_pos
#print axioms Kasumi.Impact.Atlas.TrackingLens.warm_cont
#print axioms Kasumi.Impact.Atlas.TrackingLens.warm_log
#print axioms Kasumi.Impact.Atlas.TrackingLens.shock_value
#print axioms Kasumi.Impact.Atlas.TrackingLens.flat_mask
#print axioms Kasumi.Impact.Atlas.TrackingLens.entropy_shock
