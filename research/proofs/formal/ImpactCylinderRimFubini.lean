import ImpactCylinderRimBox

/-! Integrate chart densities depending only on the transverse coordinate.
The time-axial footprint has measure twice the observation time. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

open Control
variable {r c} {T a b : ℝ}

theorem footprint_measurable (r : Rig) (T : ℝ) : MeasurableSet (footprint r T) := by
  have hi (i : Fin 2) : Measurable (fun y : Fin 2 → ℝ => y i) := measurable_pi_apply _
  have he : footprint r T = (fun y : Fin 2 → ℝ => y 0) ⁻¹' Ioo 0 T ∩
      (fun y : Fin 2 → ℝ => y 1) ⁻¹' Ioo (r.D*(T/2)-1) (r.D*(T/2)+1) :=
    Set.ext fun y => footprint_iff _
  rw [he]
  exact (hi 0 measurableSet_Ioo).inter (hi 1 measurableSet_Ioo)

theorem separate (F : ℝ → ℝ) (G : (Fin 2 → ℝ) → ℝ) :
    (∫ y : Vec, F (y 2) * G (base y)) = (∫ z, F z) * ∫ w, G w := by
  rw [← integral_prod_mul]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Axis => ℝ) 2
  have h : MeasurePreserving e :=
    measurePreserving_piFinSuccAbove (fun _ : Axis => (volume : Measure ℝ)) 2
  rw [← Measure.volume_eq_prod, ← h.integral_comp']
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  have he : (e y).2 = base y := by
    funext a
    fin_cases a <;> rfl
  dsimp only
  rw [he]
  rfl

theorem integrate_band (r : Rig) (hT : 0 < T) (h : Band c a b)
    {d : Vec → ℝ} (F : ℝ → ℝ) (hd : ∀ y, |y 2| < c.R/2 → d y = F (y 2)) :
    area (Rim.graph c) d (Control.unit (slab 0 T (sides r c T a b))) =
      (∫ z in a..b, F z) * (T*2) := by
  have hp : (fun y => d y * Control.unit (slab 0 T (sides r c T a b))
      (face (Rim.graph c) y)) =
      fun y => (Ioo a b).indicator F (y 2) * (footprint r T).indicator 1 (base y) := by
    funext y
    change d y * (cell (slab 0 T (sides r c T a b))).indicator (fun _ => 1)
      (face (Rim.graph c) y) = _
    by_cases hz : y 2 ∈ Ioo a b
    · rw [hd _ (band_core h hz),indicator_of_mem hz]
      by_cases hy : base y ∈ footprint r T
      · rw [indicator_of_mem ((band_cut h r T y).mpr ⟨hz,hy⟩),indicator_of_mem hy]
        rfl
      rw [indicator_of_not_mem (mt (fun hh => ((band_cut h r T y).mp hh).2) hy),
        indicator_of_not_mem hy]
    rw [indicator_of_not_mem (mt (fun hh => ((band_cut h r T y).mp hh).1) hz),
      indicator_of_not_mem hz,mul_zero,zero_mul]
  rw [area,hp,separate,integral_indicator_one (footprint_measurable r T),footprint_volume r hT,
    integral_indicator measurableSet_Ioo,← integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le h.ordered.le]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.footprint_measurable
#print axioms Kasumi.Impact.Atlas.Cylinder.separate
#print axioms Kasumi.Impact.Atlas.Cylinder.integrate_band
