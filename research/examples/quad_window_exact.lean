import quad_window

/-! Exact volume and interface weights of the polynomial window.
The time interval is clipped at the first wall hit, irrespective of the
sign of the wave speed. The same polynomial integrates stationary waves. -/
noncomputable section

namespace Kasumi.Drive.Window
open General Coupled Set Metric MeasureTheory

variable {R : ℝ}

/-- Antiderivative in normalized time for an uncut moving trace. -/
def primitive {K : Type*} [Field K] (s u : K) : K :=
  u - (2*(1+s^2)/3)*u^3 + ((1+4*s^2+s^4)/5)*u^5 -
    (2*(s^2+s^4)/7)*u^7 + (s^4/9)*u^9

/-- Integral of the two factors sampled on the moving line. -/
def exposure {K : Type*} [Field K] [LinearOrder K] (R s : K) : K :=
  2*R * primitive s (1 / max 1 |s|)

theorem primitive_odd (s u : ℝ) : primitive s (-u) = -primitive s u := by
  unfold primitive
  ring

theorem primitive_rate (s u : ℝ) :
    HasDerivAt (primitive s) ((1-u^2)^2 * (1-(s*u)^2)^2) u := by
  have d := hasDerivAt_id' u
  have h := (((d.sub ((d.pow 3).const_mul (2*(1+s^2)/3))).add
    ((d.pow 5).const_mul ((1+4*s^2+s^4)/5))).sub
    ((d.pow 7).const_mul (2*(s^2+s^4)/7))).add ((d.pow 9).const_mul (s^4/9))
  convert h using 1
  norm_num
  ring

theorem bump_interior (hr : 0 < R) {x : ℝ} (hx : |x| ≤ R) :
    bump R x = (1-(x/R)^2)^2 := by
  have he : |x/R| ≤ 1 := by
    rw [abs_div,abs_of_pos hr]
    exact (div_le_one hr).mpr hx
  have h : (x/R)^2 ≤ 1 := by nlinarith [sq_abs (x/R),abs_nonneg (x/R)]
  rw [bump,max_eq_right (sub_nonneg.mpr h)]

theorem edge_bounds {s t : ℝ} :
    |t| ≤ R / max 1 |s| ↔ |t| ≤ R ∧ |s*t| ≤ R := by
  rw [le_div_iff₀ (by positivity),mul_max_of_nonneg _ _ (abs_nonneg _),
    max_le_iff,mul_one,abs_mul,mul_comm |t|]

theorem trace_zero (hr : 0 < R) {s t : ℝ} (h : R / max 1 |s| ≤ |t|) :
    bump R t * bump R (s*t) = 0 := by
  have H : R ≤ |t| * max 1 |s| := (div_le_iff₀ (by positivity)).mp h
  rw [mul_max_of_nonneg _ _ (abs_nonneg _),mul_one,mul_comm |t|,← abs_mul] at H
  rcases le_max_iff.mp H with ht | ht
  · rw [bump_vanish hr ht,zero_mul]
  rw [bump_vanish hr ht,mul_zero]

theorem trace_primitive (hr : 0 < R) {s t : ℝ} (h : |t| ≤ R / max 1 |s|) :
    HasDerivAt (fun z => R * primitive s (z/R)) (bump R t * bump R (s*t)) t := by
  obtain ⟨h₁,h₂⟩ := edge_bounds.mp h
  rw [bump_interior hr h₁,bump_interior hr h₂,mul_div_assoc]
  have d := ((primitive_rate s _).comp t ((hasDerivAt_id' t).div_const R)).const_mul R
  convert d using 1
  field_simp
  ac_rfl

theorem trace_integral (hr : 0 < R) (s : ℝ) :
    (∫ t, bump R t * bump R (s*t)) = exposure R s := by
  let e := R / max 1 |s|
  have he : 0 < e := by unfold e; positivity
  have hl : -e ≤ e := by linarith
  have hz : ∀ t ∉ Ioc (-e) e, bump R t * bump R (s*t) = 0 := by
    intro t ht
    apply trace_zero hr
    by_contra! hu
    exact ht ⟨(abs_lt.mp hu).1,(abs_lt.mp hu).2.le⟩
  have C : Continuous (fun t => bump R t * bump R (s*t)) :=
    (bump_smooth R).continuous.mul ((bump_smooth R).continuous.comp
      (continuous_const.mul continuous_id))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,← intervalIntegral.integral_of_le hl,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => R * primitive s (t/R))
      (fun t ht => trace_primitive hr ((abs_le).mpr (by rw [uIcc_of_le hl] at ht; exact ht)))
      (C.intervalIntegrable _ _)]
  rw [neg_div,primitive_odd,show e/R = 1 / max 1 |s| by
    dsimp [e]
    field_simp
    exact mul_comm _ _]
  unfold exposure
  ring

theorem bump_integral (hr : 0 < R) : (∫ t, bump R t) = 16*R/15 := by
  have h := trace_integral hr 0
  have b : bump R 0 = 1 := by simp [bump]
  simpa only [zero_mul,b,mul_one] using h.trans (show exposure R 0 = 16*R/15 by
    norm_num [exposure,primitive];ring)

theorem three_factors (f g h : ℝ → ℝ) :
    (∫ y : Vec, f (y 0) * (g (y 1) * h (y 2))) =
      (∫ t, f t) * ((∫ u, g u) * ∫ z, h z) := by
  have eq : (∫ x : Fin 2 → ℝ, g (x 0) * h (x 1)) = (∫ u, g u) * ∫ z, h z := by
    rw [← integral_prod_mul]
    exact (measurePreserving_finTwoArrow (volume : Measure ℝ)).integral_comp'
      (fun z => g z.1 * h z.2)
  rw [← eq,← integral_prod_mul]
  exact (measurePreserving_piFinSuccAbove (α:=fun _ : Fin 3 => ℝ)
    (fun _ => volume) 0).integral_comp' (fun z => f z.1 * (g (z.2 0) * h (z.2 1)))

theorem four_factors (f g h k : ℝ → ℝ) :
    (∫ p : X, f (p 0) * (g (p 1) * (h (p 2) * k (p 3)))) =
      (∫ t, f t) * ((∫ u, g u) * ((∫ z, h z) * ∫ y, k y)) := by
  rw [← three_factors,← integral_prod_mul]
  exact (measurePreserving_piFinSuccAbove (α:=fun _ : Slot => ℝ)
    (fun _ => volume) 0).integral_comp' (fun z => f z.1 * (g (z.2 0) * (h (z.2 1) * k (z.2 2))))

theorem test_integral (hr : 0 < R) : (∫ p, test R p) = (16*R/15)^4 := by
  simp only [test, Fin.prod_univ_four, mul_assoc]
  rw [four_factors,bump_integral hr]
  ring

variable (M Y Z : ℝ) {b a x : ℝ}

theorem viscosity (hr : 0 < R) (hb : 0 ≤ b) (ha : 0 ≤ a) (hx : 1 < x) (d : Bool) :
    (field M Y Z b a x).geo.body (test R) ((field M Y Z b a x).visc d) =
      Heating.viscDensity b a d * (16*R/15)^4 := by
  rw [Heating.visc_eq M Y Z hb ha hx (admissible hr),test_integral hr]

def viscQ (r b a : ℚ) (d : Bool) :=
  (if d then 2*b^2+4*a^2 else 2+2*b^2) * (16*r/15)^4

theorem cast_visc (r b a : ℚ) (d : Bool) :
    (viscQ r b a d : ℝ) = Heating.viscDensity b a d * (16*(r:ℝ)/15)^4 := by
  cases d <;> simp [viscQ,Heating.viscDensity]

theorem visc_readouts {r b a : ℚ} (hr : 0 < r) (hb : 0 ≤ b) (ha : 0 ≤ a) (hx : 1 < x)
    (d : Readouts) :
    let l := (field M Y Z b a x).eight (test r) d
    l 2 = (viscQ r b a false : ℝ) ∧ l 3 = (viscQ r b a true : ℝ) := by
  intro l
  constructor
  · exact (viscosity M Y Z (Rat.cast_pos.mpr hr) (Rat.cast_nonneg.mpr hb)
      (Rat.cast_nonneg.mpr ha) hx false).trans (cast_visc _ _ _ false).symm
  · exact (viscosity M Y Z (Rat.cast_pos.mpr hr) (Rat.cast_nonneg.mpr hb)
      (Rat.cast_nonneg.mpr ha) hx true).trans (cast_visc _ _ _ true).symm

end Kasumi.Drive.Window

#print axioms Kasumi.Drive.Window.primitive_odd
#print axioms Kasumi.Drive.Window.primitive_rate
#print axioms Kasumi.Drive.Window.bump_interior
#print axioms Kasumi.Drive.Window.edge_bounds
#print axioms Kasumi.Drive.Window.trace_zero
#print axioms Kasumi.Drive.Window.trace_primitive
#print axioms Kasumi.Drive.Window.trace_integral
#print axioms Kasumi.Drive.Window.bump_integral
#print axioms Kasumi.Drive.Window.three_factors
#print axioms Kasumi.Drive.Window.four_factors
#print axioms Kasumi.Drive.Window.test_integral
#print axioms Kasumi.Drive.Window.viscosity
#print axioms Kasumi.Drive.Window.cast_visc
#print axioms Kasumi.Drive.Window.visc_readouts
