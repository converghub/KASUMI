import ImpactReleaseChart
import ImpactDilateBalance

/-! Drag has the expanding fan's actual variable density. Its weighted
volume measure and the reversible bulk work are separately integrable. -/
noncomputable section
namespace Kasumi.Impact.Film.Release
open Coupled Wedge MeasureTheory

variable (d : Setup) (a : Fluid) (u x t : ℝ) {e q : ℝ} (b i : Bool) {φ : Scalar}

def fanDensity (z : X) := Fan.rho a u (Fan.xi x t z)

def fanDrag (e q : ℝ) (φ : Scalar) :=
  bulk t e (left a u x t) (right a u x t q)
    (fun z => φ z * (fanDensity a u x t z * drift d (z 0)^2))

theorem density_integrable (hq : -a.P < q) (hn : q < 0) (e : ℝ) :
    IntegrableOn (fanDensity a u x t)
      (region t e (left a u x t) (right a u x t q)) MeasureTheory.volume := by
  let l := left a u x t
  let r := right a u x t q
  apply (Apex.integrable_iff (widening a u x t hq hn) _).mp
  have hr : IntegrableOn (fun z : X => width l r (z 0) * Fan.rho a u (Fan.raySpeed a u q z))
      (reference t e) MeasureTheory.volume := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    refine (Apex.width_cont l r).continuousOn.mul ?_
    intro z hz
    have g := (Fan.profile_smooth a u (Fan.ray_bound a u hq hn z
      ((reference_iff z).mp hz).2.1.2)).2.1
    have c : Continuous (Fan.raySpeed a u q) :=
      continuous_const.add (continuous_const.mul (continuous_apply (1 : Slot)))
    exact (g.continuousAt.comp (c.continuousAt (x := z))).continuousWithinAt
  apply Integrable.congr hr
  filter_upwards [Apex.ae_reference t e] with z hz
  simp only [fanDensity,l,r,left,right,Fan.ray_rate a u x t q hz.2]

theorem drag_integrable (hq : -a.P < q) (hn : q < 0) (hp : Continuous φ) (e : ℝ) :
    IntegrableOn (fun z => φ z * (fanDensity a u x t z * drift d (z 0)^2))
      (region t e (left a u x t) (right a u x t q)) MeasureTheory.volume := by
  have h := region_compact (b := e) (widening a u x t hq hn)
  have hD : Continuous (fun z : X => drift d (z 0)^2) :=
    (drift_smooth d).continuous.pow 2
  exact IntegrableOn.continuousOn_mul hp.continuousOn
    (IntegrableOn.mul_continuousOn (density_integrable a u x t hq hn e) hD.continuousOn h) h

theorem work_integrable (hq : -a.P < q) (hn : q < 0) (hp : ContDiff ℝ 1 φ) (e : ℝ) :
    IntegrableOn (fun z => φ z * reversible (branch d a u x t b i) z)
      (region t e (left a u x t) (right a u x t q)) MeasureTheory.volume := by
  have ho := widening (e := e) a u x t hq hn
  have h := (regular d a u x t b i hq hn .caloric).source_integrable ho hp
  apply Integrable.congr (h.sub (drag_integrable d a u x t hq hn hp.continuous e))
  filter_upwards [Apex.ae_region ho] with z hz
  simp only [Pi.sub_apply,Channel.flow,thermal_rate d a u x t b i hz.2
    (sound a u x t hq hz.1 hz.2),fanDensity,mul_add,add_sub_cancel_right]

theorem pair_rate (j : Channel) {z : X} (ht : t < z 0) (hc : 0 < Fan.C a u (Fan.xi x t z)) :
    divergence (j.flow (branch d a u x t b false)) z +
      divergence (j.flow (branch d a u x t b true)) z =
    j.weight * (reversible (branch d a u x t b false) z +
      reversible (branch d a u x t b true) z + 2 * (fanDensity a u x t z * drift d (z 0)^2)) := by
  have h := cancellation (flow d a u x t b ht hc)
  cases j with
  | density => simp [Channel.flow,Channel.weight,continuity d a u x t b _ ht hc]
  | impulse k =>
    simpa only [Channel.flow,Channel.weight,zero_mul,Fintype.sum_bool,add_comm] using h.1 k
  | energy =>
    simpa only [Channel.flow,Channel.weight,zero_mul,Fintype.sum_bool,add_comm] using h.2
  | caloric =>
    simp only [Channel.flow,Channel.weight,thermal_rate d a u x t b _ ht hc,fanDensity]
    ring

end Kasumi.Impact.Film.Release
#print axioms Kasumi.Impact.Film.Release.density_integrable
#print axioms Kasumi.Impact.Film.Release.drag_integrable
#print axioms Kasumi.Impact.Film.Release.work_integrable
#print axioms Kasumi.Impact.Film.Release.pair_rate
