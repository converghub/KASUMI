import ImpactDiffuseFrontShearThreshold

/-!
Supporting-plane inequalities on the uncertain segment. Energy and temperature are normalized
by the actual temperature jump. The upstream temperature yields a uniform lower bound on the
physically admissible heat.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

variable (D : Regime) (G : Plane → ℝ)

def reducedEnergy (s : ℝ) := G (isochore D s) / D.gain
def temperature (s : ℝ) := tval G (isochore D s) / D.gain

variable {D G} (hg : Common D.toMedium G)

include hg in
theorem temp_anchor : temperature D G (stopEntropy D) = 1 :=
  div_eq_of_eq_mul D.gain_pos.ne' (by rw [one_mul]; exact (calibrated_anchor D hg).2)

include hg in
theorem temp_positive (s : ℝ) : 0 < temperature D G s :=
  div_pos ((hg D rfl ⟨rest,rest⟩).unsheared.accounts.1.1.stable
    (isochore D s) (inv_pos.mpr D.r_pos)).1.gradient.2 D.gain_pos

include hg in
theorem strict_tangents (s t : ℝ) (h : s ≠ t) :
    temperature D G s * (t-s) < reducedEnergy D G t - reducedEnergy D G s := by
  have he : isochore D s ≠ isochore D t := fun hx => h (congrArg (fun p : Plane => p 1) hx)
  have hs : Envelope.Stable G :=
    fun p hp => ((hg D rfl ⟨rest,rest⟩).unsheared.accounts.1.1.stable p hp).1
  have ht := strict_support positive_convex hs (inv_pos.mpr D.r_pos) (inv_pos.mpr D.r_pos) he
  rw [tangent_plane,show isochore D t 0 - isochore D s 0 = 0 from sub_self _,mul_zero,
    sub_zero] at ht
  rw [temperature,reducedEnergy,reducedEnergy,div_sub_div_same,div_mul_eq_mul_div]
  exact div_lt_div_of_pos_right (lt_sub_iff_add_lt'.mpr ht) D.gain_pos

include hg in
theorem energy_step {s t : ℝ} (h : s < t) :
    (t-s) * temperature D G s < reducedEnergy D G t - reducedEnergy D G s ∧
    reducedEnergy D G t - reducedEnergy D G s < (t-s) * temperature D G t := by
  constructor
  · rw [mul_comm]
    exact strict_tangents hg _ _ h.ne
  rw [mul_comm,←neg_lt_neg_iff,neg_sub,←mul_neg,neg_sub]
  exact strict_tangents hg _ _ h.ne'

include hg in
theorem growing : StrictMono (reducedEnergy D G) := by
  intro s t h
  exact sub_pos.mp ((mul_pos (sub_pos.mpr h) (temp_positive hg _)).trans (energy_step hg h).1)

include hg in
theorem increasing_temperature : StrictMono (temperature D G) := by
  intro s t h
  have he := energy_step hg h
  exact lt_of_mul_lt_mul_left (he.1.trans he.2) (sub_pos.mpr h).le

include hg in
theorem caloric_path (y : ℝ) :
    frontHeat D G y = D.heating *
      (fraction y + (reducedEnergy D G (stopEntropy D) - reducedEnergy D G (ent D false y))) := by
  have h := (calibrated_anchor D hg).1
  have hn := D.gain_pos.ne'
  rw [frontHeat,Pi.sub_apply,Regime.heating,reducedEnergy,reducedEnergy,
    show isochore D (stopEntropy D) = anchor D from rfl,
    show isochore D (ent D false y) = hiddenState D y from rfl,h,
    sub_eq_iff_eq_add.mp (mixed_anchor D y)]
  field_simp
  ring

include hg in
theorem lower_heat (y : ℝ) : D.heating/4 < frontHeat D G y := by
  have h : ent D false y < stopEntropy D := sub_pos.mp (width_pos D y)
  have he := (fraction_range y).1.trans (lt_add_of_pos_right _ (sub_pos.mpr (growing hg h)))
  rw [caloric_path hg y]
  linarith only [mul_lt_mul_of_pos_left he D.heat_pos]

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.temp_anchor
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.temp_positive
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.strict_tangents
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.energy_step
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.growing
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.increasing_temperature
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.caloric_path
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.lower_heat
