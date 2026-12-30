import ImpactDiffuseFrontShearPulse
import ImpactDiffuseFrontShearRay

/-!
Sharp strength, localization and transmission of a vorticity peak for the physical velocity
field. The global maximum in each extension is attained exactly on the corresponding
characteristic plane. Before and after impact the trajectories are on the correct open sides.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (b Ω ε : ℝ) (j : Bool) (x : X)

theorem pulse_fields (he : 0 < ε) :
    |(body D (passing D b Ω ε) j).F x 2 0| < ε ∧
    |(body D (passing D b Ω ε) j).v x 2| < D.c*(ε/2) := by
  have ht := pulse_bound D b (scale D Ω) ε (phase D j (slow D) x) he
  change |tilt D (passing D b Ω ε) j x| < ε ∧ |velocityZ D (passing D b Ω ε) j x| < D.c*(ε/2)
  simp only [tilt,velocityZ,signal,passing,add_sub_cancel_left]
  refine ⟨?_,?_⟩
  · rw [abs_lt] at ht ⊢
    constructor <;> linarith only [ht,he]
  rw [abs_mul,abs_of_pos D.c_pos]
  exact mul_lt_mul_of_pos_left ht D.c_pos

theorem pulse_mach (he : 0 < ε) :
    DiffuseFront.laboratory D ≤ laboratory D (passing D b Ω ε) x ∧
    laboratory D (passing D b Ω ε) x < DiffuseFront.laboratory D + ε/6 := by
  rw [show ε/6 = ε/2/3 by ring]
  exact lab_margin D _ x _ (pulse_fields D b Ω ε false x he).2

theorem pulse_peak (he : 0 < ε) (hp : x 1 = position D j (slow D) b (x 0)) :
    curl (body D (passing D b Ω ε) j) x 1 = (stretchX D j)⁻¹ * Ω := by
  rw [full_pulse D _ _ _ _ _ he,(ray_iff D j _ _ _ (slow_pos D)).mpr hp]
  simp [argument,peak]

theorem off_peak (he : 0 < ε) (ho : Ω ≠ 0)
    (hp : x 1 ≠ position D j (slow D) b (x 0)) :
    |curl (body D (passing D b Ω ε) j) x 1| < (stretchX D j)⁻¹ * |Ω| := by
  have ht := mt (ray_iff D j _ _ _ (slow_pos D)).mp hp
  rw [full_pulse D _ _ _ _ _ he,abs_mul,abs_of_pos (inv_pos.mpr (stretch_pos D j)),
    abs_mul,abs_of_pos (window _).1]
  apply mul_lt_mul_of_pos_left _ (inv_pos.mpr (stretch_pos D j))
  apply mul_lt_of_lt_one_right (abs_pos.mpr ho)
  apply strict_window
  rw [argument,speed_scale]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero
    (div_ne_zero (mul_ne_zero (mul_pos two_pos (slow_pos D)).ne' ho) D.c_pos.ne')) he.ne')
    (sub_ne_zero.mpr ht)

theorem peak_location (he : 0 < ε) (ho : Ω ≠ 0) :
    |curl (body D (passing D b Ω ε) j) x 1| ≤ (stretchX D j)⁻¹ * |Ω| ∧
    (|curl (body D (passing D b Ω ε) j) x 1| = (stretchX D j)⁻¹ * |Ω| ↔
      x 1 = position D j (slow D) b (x 0)) := by
  by_cases hp : x 1 = position D j (slow D) b (x 0)
  · rw [pulse_peak D b Ω ε j x he hp,abs_mul,abs_of_pos (inv_pos.mpr (stretch_pos D j))]
    exact ⟨le_rfl,iff_of_true rfl hp⟩
  have ht := off_peak D b Ω ε j x he ho hp
  exact ⟨ht.le,iff_of_false ht.ne hp⟩

def observedCurl (z : X) :=
  curl ((select (mesh D (passing D b Ω ε)) z).phase ()) z 1

theorem before_peak (he : 0 < ε) (y z t : ℝ) (ht : t < b) :
    observedCurl D b Ω ε (station D false (slow D) b y z t) = Ω := by
  rw [observedCurl,path_in D _ _ _ _ _ _ (slow_pos D) ht,
    pulse_peak D _ _ _ _ _ he rfl]
  simp [stretchX]

theorem after_peak (he : 0 < ε) (y z t : ℝ) (ht : b < t) :
    observedCurl D b Ω ε (station D true (slow D) b y z t) = D.r*Ω := by
  rw [observedCurl,path_out D _ _ _ _ _ _ (slow_pos D) ht,
    pulse_peak D _ _ _ _ _ he rfl]
  simp [stretchX]

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.pulse_fields
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.pulse_mach
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.pulse_peak
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.off_peak
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.peak_location
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.before_peak
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.after_peak
