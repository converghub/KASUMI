import ImpactCylinderRimFubini

/-! Product integration in four coordinates. The endpoint conventions place
the shock on the pre-shock branch. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

theorem coordinates (f g : ℝ → ℝ) :
    (∫ y : Fin 2 → ℝ, f (y 0) * g (y 1)) = (∫ z, f z) * ∫ z, g z := by
  rw [← integral_prod_mul]
  let e := MeasurableEquiv.piFinTwo (fun _ => ℝ)
  have h : MeasurePreserving e :=
    measurePreserving_piFinTwo (fun _ => (volume : Measure ℝ))
  rw [← Measure.volume_eq_prod,← h.integral_comp']
  rfl

theorem four_coordinates (w u y z : ℝ → ℝ) :
    (∫ x : X, w (x 0) * (z (x 3) * (u (x 1) * y (x 2)))) =
      (∫ t, w t) * ((∫ q, z q) * ((∫ a, u a) * ∫ b, y b)) := by
  let b : (Fin 2 → ℝ) → ℝ := fun t => u (t 0) * y (t 1)
  let F : Vec → ℝ := fun p => z (p 2) * b (base p)
  have hh : (∫ p, F p) = (∫ q, z q) * ((∫ a, u a) * ∫ s, y s) := by
    unfold F
    rw [separate,←coordinates]
  rw [←hh,←integral_prod_mul]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Slot => ℝ) 0
  have h : MeasurePreserving e :=
    measurePreserving_piFinSuccAbove (fun _ : Slot => (volume : Measure ℝ)) 0
  rw [← Measure.volume_eq_prod,← h.integral_comp']
  rfl

theorem open_length (u v : ℝ) (h : u < v) :
    (∫ x, (Ioo u v).indicator (fun _ => (1 : ℝ)) x) = v-u := by
  have hh := integral_indicator_one (μ := volume) (measurableSet_Ioo (a := u) (b := v))
  rw [Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr h.le)] at hh
  exact hh

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.coordinates
#print axioms Kasumi.Impact.Atlas.Cylinder.four_coordinates
#print axioms Kasumi.Impact.Atlas.Cylinder.open_length
