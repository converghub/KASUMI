import GeneralSlideFlow
import GeneralShockTest
import GeneralShockMach

/-! Integrability and positive tested heating for the sliding fluids.
Near the moving sheet at positive times the thermal variable also
satisfies the caloric law used for the other shear constituents. -/
noncomputable section
namespace Kasumi.General.Slide
open Coupled MeasureTheory
open Impact.Atlas hiding Test

variable (s : ℝ) {φ : Scalar}

theorem caloric (c i : Bool) (x : X) (ht : 0 < x 0) (hl : |distance s x| < 1) :
    let b := (flow s).field c i
    0 < b.e x ∧ b.e x = Hidden.caloric (b.ρ x) ((flow s).entropy c i x) ∧
    b.pressure x = Hidden.pressure (b.ρ x) ((flow s).entropy c i x) ∧
    b.e x = Hidden.temperature (b.ρ x) ((flow s).entropy c i x) := by
  have hp := positive s c i x ht.le (hl.trans one_lt_two)
  dsimp only
  simp only [Hidden.pressure_eq, Hidden.temperature_eq, Hidden.caloric, flow, entropy, Real.exp_log hp]
  simp only [field, Real.log_one, zero_add, and_true]
  exact hp

theorem drift_heat : ContDiff ℝ 1 (fun x => 4 * (drift x)^2) :=
  contDiff_const.mul (drift_c1.pow 2)

theorem finite (t : Test (flow s).geo.zone φ) : FiniteHeat (flow s) φ where
  compression _ := by simp [compression]
  drag _ := by
    simp only [drag]
    exact ((drift_heat.continuous.mul t.smooth.continuous).integrable_of_hasCompactSupport
      (μ := volume) t.compact.mul_left).restrict
  visc b _ := by
    simp only [visc]
    exact ((continuous_const.mul t.smooth.continuous).integrable_of_hasCompactSupport
      (μ := volume) t.compact.mul_left).restrict
  press := by simp [Geometry.areaOK, press]
  shock := by simp [Geometry.areaOK, shock]
  slip := by
    rw [show (flow s).slip = _ from funext (slip s)]
    exact Shock.plane_integrable (Shock.exponential 0 0) s ⟨2, one_lt_two⟩ t continuous_const

theorem admissible (t : Test (flow s).geo.zone φ) : Admissible (flow s) φ :=
  ⟨solution s, compatible s, t, finite s t⟩

theorem fluid_heat : (flow s).geo.body φ ((flow s).visc false) = 2 * (flow s).geo.window φ := by
  simp [Geometry.body, Geometry.window, visc, integral_const_mul, mul_add]

theorem solid_heat : (flow s).geo.body φ ((flow s).visc true) = 0 := by
  simp [Geometry.body, visc]

theorem detected_drag (t : Test (flow s).geo.zone φ) (hn : ∀ x, 0 ≤ φ x)
    {x : X} (hx : 0 < φ x) : 0 < (flow s).geo.body φ (flow s).drag := by
  let g : Scalar := fun z => 4 * drift z ^ 2 * φ z
  have h := t.product drift_heat
  have hw : (flow s).geo.body φ (flow s).drag = (flow s).geo.window g := by
    simp only [Geometry.body, Geometry.window, drag, g]
  have he : (flow s).geo.window g = ∫ z, g z :=
    Shock.weight_integral (Shock.exponential 0 0) s ⟨2, one_lt_two⟩ h
  rw [hw, he]
  exact integral_pos_of_integrable_nonneg_nonzero (x := x) h.smooth.continuous
    (h.smooth.continuous.integrable_of_hasCompactSupport h.compact)
    (fun z => mul_nonneg (by rw [← drag s false]; exact (drag_pos s false z).le) (hn z))
    (mul_pos (by rw [← drag s false]; exact drag_pos s false x) hx).ne'

theorem detected_slip (t : Test (flow s).geo.zone φ) (hn : ∀ x, 0 ≤ φ x)
    {y : Vec} (hy : 0 < φ (face (Shock.plane s) y)) :
    0 < (flow s).geo.sheet φ (flow s).slip := by
  have hi := (finite s t).slip
  simp only [Geometry.sheet, Geometry.areaOK, slip, show (flow s).geo =
    MovingGraph.geometry (Shock.plane s) from rfl, Shock.plane_surface] at hi ⊢
  exact integral_pos_of_integrable_nonneg_nonzero (x := y)
    (continuous_const.mul (t.smooth.continuous.comp (face_cont (Shock.plane s)))) hi
    (fun _ => mul_nonneg zero_le_two (hn _)) (mul_pos zero_lt_two hy).ne'

end Kasumi.General.Slide
#print axioms Kasumi.General.Slide.caloric
#print axioms Kasumi.General.Slide.drift_heat
#print axioms Kasumi.General.Slide.finite
#print axioms Kasumi.General.Slide.admissible
#print axioms Kasumi.General.Slide.fluid_heat
#print axioms Kasumi.General.Slide.solid_heat
#print axioms Kasumi.General.Slide.detected_drag
#print axioms Kasumi.General.Slide.detected_slip
