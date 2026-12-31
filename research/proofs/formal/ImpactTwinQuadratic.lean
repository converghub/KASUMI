import ImpactTwinIntegral

/-! A detector using squared position distinguishes the two records.
Its signed response scales as the cube of time. Adding an arbitrary
affine weight has no effect, even after integration over time. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Coupled Film Set MeasureTheory

def inertiaGap (S T : Stack) :=
  (∫ s in firstRay T..S.water.v, s^2 * massDensity S s) -
  (∫ s in firstRay T..S.water.v, s^2 * massDensity T s)

variable {d : Setup} {o : Shot} {a b : Fluid} {S T : Stack} {u : Window S} {v : Window T}
  {t l r : ℝ}

theorem square_convex (l r : ℝ) : StrictConvexOn ℝ (Icc l r) (fun s => s^2) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x _ y _ hxy a b ha hb hab
  have h : a*x^2 + b*y^2 - (a*x+b*y)^2 = a*b*(x-y)^2 := by
    linear_combination -(a*x^2 + b*y^2) * hab
  simp only [smul_eq_mul]
  rw [←sub_pos,h]
  exact mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))

namespace Twin

theorem inertia_positive (p : Twin o a b S T) : 0 < inertiaGap S T :=
  sub_pos.mpr (p.convex_mass (square_convex _ _) (continuous_id.pow 2).continuousOn)

end Twin

namespace PairedFilm

variable (q : PairedFilm d o a b u v)
include q

theorem square_signal (j i : Bool) (ht : 0 < t) (he : t ≤ u.finish) (y z : ℝ) :
    detector d u v j i t y z (fun x => x^2) = t^3 * inertiaGap S T := by
  have h : ∀ A : Stack, (∫ s in firstRay T..S.water.v, (s*t)^2 * massDensity A s) =
      t^2 * ∫ s in firstRay T..S.water.v, s^2 * massDensity A s := by
    intro A
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    ring
  rw [q.detector_formula (f := fun x => x^2) j i ht he y z (continuous_id.pow 2).continuousOn,
    h,h,inertiaGap]
  ring

theorem quadratic_signal (j i : Bool) (ht : 0 < t) (he : t ≤ u.finish) (y z α β γ : ℝ) :
    detector d u v j i t y z (fun x => α+β*x+γ*x^2) = γ * t^3 * inertiaGap S T := by
  let H := massSignal (record d u) (record d v) j i t y z
  have h₁ : IntervalIntegrable (fun x => (α+β*x) * H x) volume u.left u.right :=
    (q.detector_integrable j i ht he y z (by fun_prop :
      ContinuousOn (fun x => α+β*x) (Icc (firstRay T*t) (S.water.v*t)))).intervalIntegrable
  have h₂ : IntervalIntegrable (fun x => γ*(x^2 * H x)) volume u.left u.right :=
    (q.detector_integrable j i ht he y z (continuous_id.pow 2).continuousOn).intervalIntegrable.const_mul γ
  have hm : (fun x => (α+β*x+γ*x^2) * H x) =
      (fun x => (α+β*x) * H x + γ*(x^2 * H x)) := by
    funext x
    ring
  change (∫ x in u.left..u.right, (α+β*x+γ*x^2) * H x) = _
  rw [hm,intervalIntegral.integral_add h₁ h₂,intervalIntegral.integral_const_mul]
  change detector d u v j i t y z (fun x => α+β*x) +
    γ * detector d u v j i t y z (fun x => x^2) = _
  rw [q.affine_zero j i ht he,q.square_signal j i ht he,zero_add,mul_assoc]

theorem quadratic_iff (j i : Bool) (ht : 0 < t) (he : t ≤ u.finish) (y z α β γ : ℝ) :
    detector d u v j i t y z (fun x => α+β*x+γ*x^2) = 0 ↔ γ = 0 := by
  rw [q.quadratic_signal j i ht he,mul_assoc,mul_eq_zero,
    or_iff_left (mul_pos (pow_pos ht 3) q.twin.inertia_positive).ne']

theorem time_signal (j i : Bool) (hl : 0 ≤ l) (hr : l ≤ r) (he : r ≤ u.finish)
    (y z α β γ : ℝ) :
    (∫ t in l..r, detector d u v j i t y z (fun x => α+β*x+γ*x^2)) =
      γ * (r^4-l^4)/4 * inertiaGap S T := by
  have h : (∫ t in l..r, detector d u v j i t y z (fun x => α+β*x+γ*x^2)) =
      (∫ t in l..r, γ * t^3 * inertiaGap S T) := by
    rw [intervalIntegral.integral_of_le hr,intervalIntegral.integral_of_le hr]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    exact q.quadratic_signal j i (hl.trans_lt ht.1) (ht.2.trans he) y z α β γ
  have hd (t : ℝ) (_ : t ∈ uIcc l r) :
      HasDerivAt (fun s => γ * s^4/4 * inertiaGap S T) (γ * t^3 * inertiaGap S T) t := by
    apply (((((hasDerivAt_id' t).pow 4).const_mul γ).div_const 4).mul_const _).congr_deriv
    ring
  rw [h,intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop :
      Continuous (fun t => γ*t^3 * inertiaGap S T)) _ _)]
  ring

end PairedFilm

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.square_convex
#print axioms Kasumi.Impact.Echo.Twin.inertia_positive
#print axioms Kasumi.Impact.Echo.PairedFilm.square_signal
#print axioms Kasumi.Impact.Echo.PairedFilm.quadratic_signal
#print axioms Kasumi.Impact.Echo.PairedFilm.quadratic_iff
#print axioms Kasumi.Impact.Echo.PairedFilm.time_signal
