import quad_window_moments

/-! Closed forms for the two heat entries on the moving plane
and the reversible pressure work. The integration uses time and
the two transverse coordinates, without an extra speed factor. -/
noncomputable section

namespace Kasumi.Drive.Window
open General Coupled Set Metric MeasureTheory

variable {R x b a : ℝ} (M Y Z : ℝ)

theorem face_product (R : ℝ) (hx : 1 < x) (y : Vec) :
    test R ((Heating.shape M x).point y) =
      (bump R (y 0) * bump R ((M-x)*y 0)) * (bump R (y 1) * bump R (y 2)) := by
  rw [test,Fin.prod_univ_four,Heating.shape,wave_Q hx,mul_assoc _ (bump R _) (bump R _)]
  rfl

theorem sheet_product (hr : 0 < R) (hx : 1 < x)
    (C : ℝ) (f g : ℝ → ℝ) (q : Vec → ℝ)
    (h : ∀ y, q y = C * (f (y 1) * g (y 2))) :
    (Heating.shape M x).sheet (test R) q =
      C * (exposure R (M-x) * ((∫ t, f t * bump R t) * ∫ t, g t * bump R t)) := by
  rw [Geometry.sheet, show (Heating.shape M x).surface = volume from Shock.plane_surface _]
  rw [← trace_integral hr,← three_factors,← integral_const_mul]
  congr 1
  funext y
  rw [h,face_product M R hx]
  ring

def area {K : Type*} [Field K] [LinearOrder K] (R s : K) :=
  exposure R s * (16*R/15)^2

def surface (R M Y Z x : ℝ) :=
  exposure R (M-x) * (moment R (-Z/x) * moment R (Y/x))

theorem sheet_area (hr : 0 < R) (hx : 1 < x) :
    (Heating.shape M x).sheet (test R) (fun _ => 1) = area R (M-x) := by
  have e := sheet_product M hr hx 1 (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun _ => by simp)
  simp only [one_mul,bump_integral hr] at e
  rw [area, sq]
  exact e

theorem sheet_profile (hr : 0 < R) (hx : 1 < x) (C : ℝ) (q : Vec → ℝ)
    (h : ∀ y, q y = C * Heating.amplitude (-Z*y 1+Y*y 2) x) :
    (Heating.shape M x).sheet (test R) q = C * surface R M Y Z x := by
  rw [surface,← exp_integral hr,← exp_integral hr]
  apply sheet_product M hr hx
  intro y
  rw [h,Heating.amplitude,add_div,Real.exp_add]
  simp only [div_mul_eq_mul_div]

theorem slip (hr : 0 < R) (hb : 0 ≤ b) (ha : 0 ≤ a) (hx : 1 < x) :
    (field M Y Z b a x).geo.sheet (test R) (field M Y Z b a x).slip =
      2 * area R (M-x) := by
  change (Heating.shape M x).sheet _ _ = _
  rw [← sheet_area M hr hx,Geometry.sheet,Geometry.sheet,← integral_const_mul]
  simp only [Heating.slip_density M Y Z hb ha,one_mul]

theorem shock (hr : 0 < R) (hb : 0 ≤ b) (ha : 0 ≤ a) (hx : 1 < x) :
    (field M Y Z b a x).geo.sheet (test R) (field M Y Z b a x).shock =
      heat x * surface R M Y Z x :=
  sheet_profile M Y Z hr hx _ _ (Heating.shock_law M Y Z hb ha hx)

theorem work (hr : 0 < R) (hb : 0 ≤ b) (ha : 0 ≤ a) (hx : 1 < x) :
    (field M Y Z b a x).reversible (test R) =
      Heating.work x * surface R M Y Z x := by
  rw [Heating.reversible_eq]
  exact sheet_profile M Y Z hr hx _ _ (Heating.press_law M Y Z hb ha hx)

theorem cast_area (r s : ℚ) : ((area r s : ℚ) : ℝ) = area (r:ℝ) (s:ℝ) := by
  simp [area, exposure, primitive]

theorem surface_axis (R M x : ℝ) : surface R M 0 0 x = area R (M-x) := by
  simp [surface,moment_zero,area,sq]

theorem slip_readout {r m c : ℚ} (hr : 0 < r) (hb : 0 ≤ b) (ha : 0 ≤ a) (hx : 1 < c)
    (d : Readouts) :
    (field m Y Z b a c).eight (test r) d 4 = ((2 * area r (m-c) : ℚ) : ℝ) := by
  have eq := slip m Y Z (Rat.cast_pos.mpr hr) hb ha (show (1:ℝ) < c by exact_mod_cast hx)
  simp only [Rat.cast_mul,Rat.cast_ofNat,cast_area,Rat.cast_sub]
  exact eq

theorem axis_readout {r m c : ℚ} (hr : 0 < r) (hb : 0 ≤ b) (ha : 0 ≤ a) (hx : 1 < c)
    (d : Readouts) :
    (field m 0 0 b a c).eight (test r) d 0 = ((trialHeat c * area r (m-c) : ℚ) : ℝ) := by
  have eq := shock m 0 0 (Rat.cast_pos.mpr hr) hb ha (show (1:ℝ) < c by exact_mod_cast hx)
  rw [surface_axis] at eq
  simp only [Rat.cast_mul,cast_area,Rat.cast_sub]
  have h : (trialHeat c : ℝ) = heat c := by simp [trialHeat,heat]
  rw [h]
  exact eq

end Kasumi.Drive.Window

#print axioms Kasumi.Drive.Window.face_product
#print axioms Kasumi.Drive.Window.sheet_product
#print axioms Kasumi.Drive.Window.sheet_area
#print axioms Kasumi.Drive.Window.sheet_profile
#print axioms Kasumi.Drive.Window.slip
#print axioms Kasumi.Drive.Window.shock
#print axioms Kasumi.Drive.Window.work
#print axioms Kasumi.Drive.Window.cast_area
#print axioms Kasumi.Drive.Window.surface_axis
#print axioms Kasumi.Drive.Window.slip_readout
#print axioms Kasumi.Drive.Window.axis_readout
