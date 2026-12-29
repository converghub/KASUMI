import ImpactTwinQuadratic

/-! A two-number reading from a single masked record. With the
receiving liquid and initial depth known, the recorded arrival time
determines the gas-side integration endpoint. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Coupled Film Set MeasureTheory

def receivedRise (R : Fluid) (depth : ℝ) (C : Capture) :=
  (R.ρ * (depth/C.arrival)^2 - R.A)/R.B

def densityTrace (C : Capture) (j i : Bool) (t y z x : ℝ) :=
  let p : X := ![t,x,y,z]
  (sample C j i p).ρ p

def gauge (R : Fluid) (depth left : ℝ) (j i : Bool) (t y z : ℝ) (f : ℝ → ℝ)
    (C : Capture) :=
  ∫ x in left..R.v (receivedRise R depth C)*t, f x * densityTrace C j i t y z x

def reading (R : Fluid) (depth left : ℝ) (j i : Bool) (t y z : ℝ) (f : ℝ → ℝ)
    (C : Capture) := (C.arrival,gauge R depth left j i t y z f C)

variable {d : Setup} {o : Shot} {a b : Fluid} {S T : Stack} {u : Window S} {v : Window T}
  {t l : ℝ} {f : ℝ → ℝ}

theorem measured_rise (d : Setup) (u : Window S) :
    receivedRise S.liquid S.depth (record d u) = S.water.d := by
  have h : S.depth / (record d u).arrival = S.water.s :=
    (div_eq_iff S.time_pos.ne').mpr S.timing.symm
  have hK : S.liquid.ρ * S.water.s^2 = S.liquid.K S.water.d := by
    change S.liquid.ρ * S.liquid.s S.water.d ^ 2 = _
    rw [pow_two,←mul_assoc,S.liquid.rho_s,S.liquid.Zs S.water.strong.le]
  rw [receivedRise,h,hK,Fluid.K,add_sub_cancel_left,mul_div_cancel_left₀ _ S.liquid.B_pos.ne']

theorem gauge_integrable (d : Setup) (u : Window S) (hn : S.gas.delta S.liquid.load < 0)
    (j i : Bool) (ht : 0 < t) (he : t ≤ u.finish) (y z : ℝ) (hl : l ≤ S.water.v*t)
    (hf : ContinuousOn f (Icc l (S.water.v*t))) :
    IntervalIntegrable (fun x => f x * densityTrace (record d u) j i t y z x)
      volume l (S.water.v*t) := by
  have hc := (mass_continuous hn).comp (continuous_id.div_const t)
  apply ContinuousOn.intervalIntegrable_of_Icc hl
  apply (hf.mul hc.continuousOn).congr
  intro x hx
  let p : X := ![t,x,y,z]
  have hs : p 1 = (x/t) * p 0 := (div_mul_cancel₀ x ht.ne').symm
  have hv := (ray_sample d u j i hn (z := p) ht he hs ((div_le_iff₀ ht).mpr hx.2)).2
  exact congrArg (f x * ·) hv

namespace PairedFilm

variable (q : PairedFilm d o a b u v)
include q

theorem gauge_gap (j i : Bool) (ht : 0 < t) (he : t ≤ u.finish) (y z : ℝ)
    (hf : ContinuousOn f (Icc u.left (S.water.v*t))) :
    gauge S.liquid S.depth u.left j i t y z f (record d u) -
    gauge S.liquid S.depth u.left j i t y z f (record d v) =
    detector d u v j i t y z f := by
  have p := q.twin
  have h := measured_rise d v
  rw [←p.common.liquid,←p.common.depth,←p.common.water] at h
  have hx := q.recorded_segment ht he
  have hl := hx.1.trans hx.2.1.le
  have hi := gauge_integrable d u p.released.1 j i ht he y z hl hf
  have hm := p.common.water
  have hk := gauge_integrable d v p.released.2 j i ht (he.trans_eq q.shared.finish) y z
    (l := u.left) (f := f) (by rw [←hm]; exact hl) (by rw [←hm]; exact hf)
  rw [←hm] at hk
  have hz (x : ℝ) (hx' : x ∉ Ioc u.left (S.water.v*t)) :
      f x * massSignal (record d u) (record d v) j i t y z x = 0 := by
    rw [q.signal_off j i he y z (show x ∉ Ioc (firstRay T*t) (S.water.v*t) from
      fun k => hx' (Ioc_subset_Ioc hx.1 le_rfl k)),mul_zero]
  rw [gauge,gauge,measured_rise,h,show S.liquid.v S.water.d = S.water.v from rfl,
    ←intervalIntegral.integral_sub hi hk,detector,restrict_weights le_rfl hl hx.2.2 hz]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [←mul_sub]
  rfl

theorem gauge_quadratic (j i : Bool) (ht : 0 < t) (he : t ≤ u.finish) (y z α β γ : ℝ) :
    let G := gauge S.liquid S.depth u.left j i t y z (fun x => α+β*x+γ*x^2)
    G (record d u) - G (record d v) = γ * t^3 * inertiaGap S T := by
  have hf : Continuous (fun x : ℝ => α+β*x+γ*x^2) := by fun_prop
  exact (q.gauge_gap j i ht he y z hf.continuousOn).trans
    (q.quadratic_signal j i ht he y z α β γ)

theorem gauge_strict (j i : Bool) (ht : 0 < t) (he : t ≤ u.finish) (y z : ℝ)
    (hf : StrictConvexOn ℝ (Icc u.left (S.water.v*t)) f)
    (hc : ContinuousOn f (Icc u.left (S.water.v*t))) :
    gauge S.liquid S.depth u.left j i t y z f (record d v) <
    gauge S.liquid S.depth u.left j i t y z f (record d u) := by
  have hs := Icc_subset_Icc (q.recorded_segment ht he).1 (le_refl (S.water.v*t))
  rw [←sub_pos,q.gauge_gap j i ht he y z hc]
  exact q.convex_positive j i ht he y z (hf.subset hs (convex_Icc _ _)) (hc.mono hs)

end PairedFilm

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.measured_rise
#print axioms Kasumi.Impact.Echo.gauge_integrable
#print axioms Kasumi.Impact.Echo.PairedFilm.gauge_gap
#print axioms Kasumi.Impact.Echo.PairedFilm.gauge_quadratic
#print axioms Kasumi.Impact.Echo.PairedFilm.gauge_strict
