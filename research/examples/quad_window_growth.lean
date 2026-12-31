import quad_window_bulk

/-! Weak energy growth against the centered window. The continuous
crease cancels by reflection. Gauss' identity retains the pressure
jump at the moving sheet, including its orientation. -/
noncomputable section
namespace Kasumi.Drive.Window
open General Coupled Set Metric MeasureTheory Heating

variable {R x : ℝ} (M Y Z b a : ℝ)

/-- Time contribution common to drag and growth. -/
def driftValue (R : ℝ) := 4*moment R (-4)*(16*R/15)^3

theorem drift_square (z : X) : Slide.drift z ^ 2 = Real.exp (-4*z 0) := by
  rw [Slide.drift,sq,← Real.exp_add]
  congr 1
  ring

theorem drift_integral (hr : 0 < R) :
    (∫ z, 4 * (Slide.drift z)^2 * test R z) = driftValue R := by
  rw [driftValue,← exp_integral hr,← bump_integral hr]
  have h := four_factors (fun t => Real.exp (-4*t) * bump R t) (bump R) (bump R) (bump R)
  rw [show ∀ a b : ℝ, 4*a*b^3 = 4*(a*(b*(b*b))) by intros; ring,
    ← h,← integral_const_mul]
  congr 1
  funext z
  simp only [drift_square,test,Fin.prod_univ_four,mul_assoc]

theorem baseline_smooth : ContDiff ℝ 1 (baseline b a) := by
  have h := contDiff_apply (n:=1) ℝ ℝ (0 : Slot)
  exact ((contDiff_const.add (contDiff_const.mul h)).sub
    (((contDiff_const.mul h).exp).pow 2)).add (contDiff_const.mul h)

theorem baseline_time (z : X) :
    dx 0 (baseline b a) z = (2+4*(b^2+a^2)) + 4*(Slide.drift z)^2 := by
  have h : HasDerivAt (fun t : ℝ => ray 0 z t 0) 1 0 := by
    simpa [ray,basis] using (hasDerivAt_id' (0:ℝ)).const_add (z 0)
  have k := (((h.const_mul 2).const_add 13).sub
    (((h.const_mul (-2)).exp).pow 2)).add (h.const_mul (4*(b^2+a^2)))
  have g := (along ((baseline_smooth b a).differentiable le_rfl z) 0).unique k
  rw [g,ray_zero,Slide.drift]
  norm_num
  ring

theorem baseline_integral (hr : 0 < R) :
    (∫ z, baseline b a z * dx 0 (test R) z) =
      -((2+4*(b^2+a^2))*(16*R/15)^4 + driftValue R) := by
  have hf := baseline_smooth b a
  have h := admissible hr
  have j := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ:=volume) (v:=basis 0) (f:=baseline b a) (g:=test R)
    (bulk_integrable h.smooth.continuous h.compact (dx_cont hf 0))
    (bulk_integrable (dx_cont h.smooth 0) (h.compact.fderiv_apply ℝ _) hf.continuous)
    (bulk_integrable h.smooth.continuous h.compact hf.continuous)
    (hf.differentiable le_rfl) (h.smooth.differentiable le_rfl)
  change (∫ z, baseline b a z * dx 0 (test R) z) =
    -(∫ z, dx 0 (baseline b a) z * test R z) at j
  rw [j]
  have he : Continuous (fun z => 4*(Slide.drift z)^2) := by
    unfold Slide.drift
    fun_prop
  simp only [baseline_time,add_mul (2+4*(b^2+a^2))]
  rw [integral_add
    (bulk_integrable h.smooth.continuous h.compact continuous_const)
    (bulk_integrable h.smooth.continuous h.compact he),integral_const_mul,
    test_integral hr,drift_integral hr]

def crease (s : ℝ) (z : X) := -Real.arctan |Slide.distance s z|

theorem crease_continuous (s : ℝ) : Continuous (crease s) :=
  (Real.continuous_arctan.comp (show Continuous (fun z => |Slide.distance s z|) by
    unfold Slide.distance
    fun_prop)).neg

theorem crease_integral (s R : ℝ) : (∫ z, crease s z * dx 0 (test R) z) = 0 := by
  apply odd_integral
  intro p
  have k : Slide.distance s (reflect p) = -Slide.distance s p := by
    rw [Slide.distance,Slide.distance,(reflect_axes p).1,(reflect_axes p).2.1]
    ring
  rw [reflect_time,crease,crease,k,abs_neg,mul_neg]

theorem pressure_integral (hr : 0 < R) (hx : 1 < x) :
    (shape M x).body (dx 0 (test R)) (fun c _ => gasHeat x c) =
      (M-x) * (pressure x - 1/2) * area R (M-x) := by
  let v := fun c : Bool => fun z => gasHeat x c * test R z
  have h (c : Bool) : Test (shape M x).zone (v c) := (admissible hr).product contDiff_const
  have e := (MovingGraph.variation (Shock.plane (M-(wave x).Q)) (by change (1:Slot) ≠ 0; decide)).gauss 0 v h
  change (∑ c, ∫ p in (shape M x).cell c, dx 0 (v c) p) =
    -(∫ y, (shape M x).edge 0 v y ∂(shape M x).surface) at e
  have t (c : Bool) (p : X) : dx 0 (v c) p = gasHeat x c * dx 0 (test R) p := by
    unfold v dx
    rw [fderiv_const_mul ((test_smooth R).differentiable le_rfl p)]
    rfl
  have w (y : Vec) : (shape M x).edge 0 v y =
      -((M-x) * (pressure x-1/2)) * test R ((shape M x).point y) := by
    change -(shape M x).speed y * (gasHeat x true * test R ((shape M x).point y) -
      gasHeat x false * test R ((shape M x).point y)) = _
    have s : (shape M x).speed y = M-x :=
      (Shock.plane_speed _ y).trans (congrArg (M-·) (wave_Q hx))
    rw [s,gasHeat,gasHeat]
    simp only [if_true, Bool.false_eq_true, if_false]
    ring
  rw [Geometry.body,← sheet_area M hr hx,Geometry.sheet]
  simpa only [t,w,one_mul,integral_const_mul,neg_mul,integral_neg,neg_neg] using e

def growthValue (R M b a x : ℝ) :=
  (2+4*(b^2+a^2))*(16*R/15)^4 + driftValue R -
    (M-x)*(pressure x-1/2)*area R (M-x)

theorem growth (hr : 0 < R) (hx : 1 < x) :
    (field M Y Z b a x).growth (test R) = growthValue R M b a x := by
  have h := admissible hr
  have hc := dx_cont h.smooth 0
  have hs : HasCompactSupport (dx 0 (test R)) := h.compact.fderiv_apply ℝ _
  have hb := (baseline_smooth b a).continuous
  have hf (c : Bool) : Continuous (fun z => baseline b a z + gasHeat x c) :=
    hb.add continuous_const
  rw [growth_eq M Y Z b a hx]
  change -((shape M x).body (dx 0 (test R))
    (fun c z => baseline b a z + gasHeat x c + crease (M-x) z)) = _
  rw [body_add M x hc hs hf (fun _ => crease_continuous _),
    body_add M x hc hs (fun _ => hb) (g:=fun c _ => gasHeat x c) (fun _ => continuous_const),
    full_body M hx hc hs hb,full_body M hx hc hs (crease_continuous _),
    pressure_integral M hr hx,baseline_integral b a hr,crease_integral,growthValue]
  ring

end Kasumi.Drive.Window

#print axioms Kasumi.Drive.Window.drift_square
#print axioms Kasumi.Drive.Window.drift_integral
#print axioms Kasumi.Drive.Window.baseline_smooth
#print axioms Kasumi.Drive.Window.baseline_time
#print axioms Kasumi.Drive.Window.baseline_integral
#print axioms Kasumi.Drive.Window.crease_continuous
#print axioms Kasumi.Drive.Window.crease_integral
#print axioms Kasumi.Drive.Window.pressure_integral
#print axioms Kasumi.Drive.Window.growth
