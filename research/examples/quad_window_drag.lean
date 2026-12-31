import quad_window_growth

/-! Exact bulk drag. Reflection gives each of the two network laws
half of the time-axial rectangle even when a front exits through a
wall. First and second exponential moments retain the transverse shear. -/
noncomputable section
namespace Kasumi.Drive.Window
open General Coupled MeasureTheory Heating

variable {R x : ℝ} (M Y Z b a : ℝ)

theorem shear_integral (hr : 0 < R) :
    (∫ z : X, 44*(b^2+a^2)*(z 2)^2 * test R z) =
      44*(b^2+a^2)*(16*R^3/105)*(16*R/15)^3 := by
  have h := four_factors (bump R) (bump R) (fun t => t^2*bump R t) (bump R)
  rw [second_integral hr,bump_integral hr] at h
  calc
    _ = 44*(b^2+a^2)*∫ z : X, bump R (z 0) * (bump R (z 1) *
        ((z 2)^2*bump R (z 2) * bump R (z 3))) := by
      rw [← integral_const_mul]
      congr 1
      funext z
      rw [test,Fin.prod_univ_four]
      ring
    _ = _ := by rw [h]; ring

theorem independent_continuous : Continuous (independent b a) := by
  unfold independent Slide.drift
  fun_prop

theorem independent_integral (hr : 0 < R) :
    (∫ z, independent b a z * test R z) =
      driftValue R + 44*(b^2+a^2)*(16*R^3/105)*(16*R/15)^3 := by
  have hf := (test_smooth R).continuous
  have hs := (admissible hr).compact
  have u : Continuous (fun z => 4*(Slide.drift z)^2) := by unfold Slide.drift; fun_prop
  have v : Continuous (fun z : X => 44*(b^2+a^2)*(z 2)^2) := by fun_prop
  simp only [independent,add_mul _ _ (test R _)]
  rw [integral_add (bulk_integrable hf hs u) (bulk_integrable hf hs v),
    drift_integral hr,shear_integral b a hr]

def profile (k l : ℝ) (z : X) := Real.exp (k*z 2) * Real.exp (l*z 3)

theorem profile_continuous (k l : ℝ) : Continuous (profile k l) := by
  unfold profile
  fun_prop

theorem profile_square (k l : ℝ) (z : X) :
    (profile k l z)^2 = profile (2*k) (2*l) z := by
  rw [profile,profile,mul_pow,sq,sq,← Real.exp_add,← Real.exp_add]
  ring_nf

theorem profile_integral (hr : 0 < R) (k l : ℝ) :
    (∫ z, profile k l z * test R z) =
      (16*R/15)^2 * (moment R k * moment R l) := by
  have h := four_factors (bump R) (bump R) (fun t => Real.exp (k*t)*bump R t)
    (fun t => Real.exp (l*t)*bump R t)
  rw [exp_integral hr,exp_integral hr,bump_integral hr] at h
  rw [sq,mul_assoc,← h]
  congr 1
  funext z
  rw [test,Fin.prod_univ_four,profile]
  ring

/-- Integrated transverse reaction network evaluated at velocity scale q.
The inputs u and v are products of two one-dimensional moments. -/
def transverseValue {K : Type*} [Field K] (W x q u v : K) :=
  10*q^2*v - 16*x*q*u + 24*x^2*W^2

def reaction (x q k l : ℝ) (z : X) := network x (q * profile k l z)

theorem reaction_continuous (x q k l : ℝ) : Continuous (reaction x q k l) := by
  unfold reaction network profile
  fun_prop

theorem reaction_integral (hr : 0 < R) (x q k l : ℝ) :
    (∫ z, reaction x q k l z * test R z) =
      (16*R/15)^2 * transverseValue (16*R/15) x q
        (moment R k * moment R l) (moment R (2*k) * moment R (2*l)) := by
  have hf := (test_smooth R).continuous
  have hs := (admissible hr).compact
  have j (z : X) : reaction x q k l z * test R z =
      (10*q^2 * (profile (2*k) (2*l) z * test R z) -
        16*x*q * (profile k l z * test R z)) + 24*x^2 * test R z := by
    rw [reaction,network,← profile_square]
    ring
  have i (h g c : ℝ) := (bulk_integrable hf hs (profile_continuous h g)).const_mul c
  have it := (hf.integrable_of_hasCompactSupport (μ:=volume) hs).const_mul (24*x^2)
  have iu : Integrable (fun z => 10*q^2 * (profile (2*k) (2*l) z * test R z) -
      16*x*q * (profile k l z * test R z)) :=
    (i (2*k) (2*l) (10*q^2)).sub (i k l (16*x*q))
  simp only [j]
  rw [integral_add iu it, integral_sub (i _ _ _) (i _ _ _),
    integral_const_mul,integral_const_mul,integral_const_mul,
    profile_integral hr,profile_integral hr,test_integral hr,transverseValue]
  ring

def speed {K : Type*} [Field K] (x : K) (c : Bool) := if c then (x+2/x)/3 else x

theorem speed_eq (hx : 1 < x) (c : Bool) : Shock.velocityScale (wave x) c = speed x c := by
  cases c
  · exact wave_Q hx
  rw [scale_eq hx,speed,if_pos rfl]
  ring

theorem drag_formula (hx : 1 < x) (c : Bool) (z : X) :
    (field M Y Z b a x).drag c z =
      independent b a z + reaction x (speed x c) (-Z/x) (Y/x) z := by
  rw [drag_density,wave_Q hx,reaction,offset,speed_eq hx,amplitude_eq Y Z hx,
    amplitude,phase,add_div,Real.exp_add,profile]
  simp only [div_mul_eq_mul_div]

def dragValue (R Y Z b a x : ℝ) :=
  let W := 16*R/15
  let k := -Z/x
  let l := Y/x
  let u := moment R k * moment R l
  let v := moment R (2*k) * moment R (2*l)
  driftValue R + 44*(b^2+a^2)*(16*R^3/105)*W^3 +
    W^2/2 * (transverseValue W x (speed x true) u v +
      transverseValue W x (speed x false) u v)

theorem drag (hr : 0 < R) (hx : 1 < x) :
    (field M Y Z b a x).geo.body (test R) (field M Y Z b a x).drag =
      dragValue R Y Z b a x := by
  let f := fun c => reaction x (speed x c) (-Z/x) (Y/x)
  have hc (c) : Continuous (f c) := reaction_continuous _ _ _ _
  have he (c z) : f c (reflect z) = f c z := by
    simp only [f,reaction,profile,(reflect_axes z).2.2.1,(reflect_axes z).2.2.2]
  have hg : (field M Y Z b a x).drag = fun c z => independent b a z + f c z :=
    funext fun c => funext fun z => drag_formula M Y Z b a hx c z
  have hf := (test_smooth R).continuous
  have hs := (admissible hr).compact
  have hi := independent_continuous b a
  change (shape M x).body _ _ = _
  rw [hg,body_add M x hf hs (fun _ => hi) hc,full_body M hx hf hs hi,
    independent_integral b a hr,even_body M hr hx hc he]
  dsimp only [f,dragValue]
  rw [reaction_integral hr,reaction_integral hr]
  ring

end Kasumi.Drive.Window

#print axioms Kasumi.Drive.Window.shear_integral
#print axioms Kasumi.Drive.Window.independent_continuous
#print axioms Kasumi.Drive.Window.independent_integral
#print axioms Kasumi.Drive.Window.profile_continuous
#print axioms Kasumi.Drive.Window.profile_square
#print axioms Kasumi.Drive.Window.profile_integral
#print axioms Kasumi.Drive.Window.reaction_continuous
#print axioms Kasumi.Drive.Window.reaction_integral
#print axioms Kasumi.Drive.Window.speed_eq
#print axioms Kasumi.Drive.Window.drag_formula
#print axioms Kasumi.Drive.Window.drag
