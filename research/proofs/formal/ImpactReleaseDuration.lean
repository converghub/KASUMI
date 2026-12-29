import ImpactReleaseStages
import ImpactReleaseMass

/-! Remove exactly the mass in expansion from the two shear integrals.
The correction is strictly smaller than half the original mass-time. -/
noncomputable section
namespace Kasumi.Impact.Film.Release
open Coupled Wedge MeasureTheory

variable {S : Stack} (w : Window S) {f : ℝ → ℝ}

def uptake (S : Stack) := slope S.water.post (S.water.delta S.load)
def deficit := uptake S * (w.finish - S.arrive)^2 / 2
def exposure := waterMass S * elapsed w - deficit w

theorem plateau_mass (hn : Expanding S) (t : ℝ) :
    S.water.post.ρ * width (path 0 0 S.water.v) (reverseLine S) t +
    (S.water.out S.load).ρ * width (forward S) (aligned S) t +
    uptake S * (t-S.arrive) = waterMass S := by
  unfold Expanding at hn
  simp only [width,reverseLine,aligned,forward,path_pos,zero_add,sub_zero,
    S.water.rear_fan S.load hn,Incident.tip,if_pos hn,Incident.out,dif_pos hn,Stack.speed,
    S.water.speed_fan S.load hn.le,Fan.terminal,uptake,slope,Fan.head,Fan.tail]
  linear_combination at_arrival S

theorem uptake_bound (hn : Expanding S) :
    uptake S * (w.finish-S.arrive) ≤ waterMass S := by
  have hw := w.before_return (ne_of_lt hn) _ ⟨w.late.le,le_rfl⟩
  have hu : Ordered S.arrive w.finish (forward S) (aligned S) :=
    paths_ordered (S.water.rear_order S.load).2.le le_rfl
  rw [←plateau_mass hn w.finish]
  exact le_add_of_nonneg_left (add_nonneg
    (mul_nonneg S.water.post.density.le (sub_nonneg.mpr hw))
    (mul_nonneg (S.water.out S.load).density.le
      (sub_nonneg.mpr (hu _ ⟨w.late.le,le_rfl⟩))))

theorem exposure_bounds (hn : Expanding S) :
    waterMass S * elapsed w / 2 < exposure w ∧ exposure w < waterMass S * elapsed w := by
  have hu : 0 < uptake S := slope_pos _ (S.water.range S.load) hn
  have hv := sub_pos.mpr w.late
  have he : w.finish - S.arrive < elapsed w :=
    sub_lt_sub_left (w.early.trans S.time_pos) _
  have hr := (mul_le_mul_of_nonneg_right (uptake_bound w hn) hv.le).trans_lt
    (mul_lt_mul_of_pos_left he (water_mass_pos S))
  unfold exposure deficit
  constructor
  · linarith only [hr]
  exact sub_lt_self _ (div_pos (mul_pos hu (sq_pos_of_pos hv)) zero_lt_two)

theorem exposure_pos (hn : Expanding S) : 0 < exposure w :=
  (div_pos (mul_pos (water_mass_pos S) (elapsed_pos w)) zero_lt_two).trans (exposure_bounds w hn).1

theorem late_duration (hn : Expanding S) (hf : Continuous f) :
    water (duration S.arrive w.finish f) (upstream w) +
    water (duration S.arrive w.finish f) (downstream w) +
    uptake S * (∫ t in S.arrive..w.finish, (t-S.arrive)*f t) =
      waterMass S * ∫ t in S.arrive..w.finish, f t := by
  have hi (l r : Line) : IntervalIntegrable (fun t => width l r t * f t)
      MeasureTheory.volume S.arrive w.finish := by
    apply Continuous.intervalIntegrable
    unfold width pos
    fun_prop
  have hj : IntervalIntegrable (fun t => (t-S.arrive)*f t)
      MeasureTheory.volume S.arrive w.finish := by
    apply Continuous.intervalIntegrable
    fun_prop
  simp only [upstream,downstream,moving,water,zero_add,add_zero,duration]
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_add ((hi _ _).const_mul _) ((hi _ _).const_mul _),
    ←intervalIntegral.integral_add (((hi _ _).const_mul _).add ((hi _ _).const_mul _))
      (hj.const_mul _)]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [←mul_assoc,←add_mul,plateau_mass hn]

theorem water_duration (hn : Expanding S) (hf : Continuous f) :
    throughout w (fun a e => water (duration a e f)) +
      uptake S * (∫ t in S.arrive..w.finish, (t-S.arrive)*f t) =
      waterMass S * ∫ t in w.start..w.finish, f t := by
  rw [throughout,early,water_before,water_cross w hf,add_assoc (_+_),late_duration w hn hf,
    Film.weighted w _ hf]

theorem steel_duration (h : S.Oriented) (hf : Continuous f) :
    throughout w (fun a e => steel (duration a e f)) =
      steelMass w * ∫ t in w.start..w.finish, f t := by
  rw [←Film.steel_duration w h hf,throughout,early,timeline]
  have n (F : Line → Line → ℝ) : steel F (returnFlow S) = 0 := by
    rw [returnFlow]
    split <;> simp only [steel,add_zero]
  simp only [coupled,upstream,downstream,steel,n,zero_add]

theorem duration_one (hn : Expanding S) :
    throughout w (fun a e => water (duration a e 1)) = exposure w := by
  have h := water_duration w hn (f := fun _ => 1) continuous_const
  have hi : (∫ t in S.arrive..w.finish, (t-S.arrive)*(1:ℝ)) = (w.finish-S.arrive)^2/2 := by
    have hd (t : ℝ) : HasDerivAt (fun x => (x-S.arrive)^2/2) ((t-S.arrive)*1) t := by
      apply ((((hasDerivAt_id' t).sub_const S.arrive).pow 2).div_const 2).congr_deriv
      norm_num
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    ring
  rw [time_integral,hi] at h
  unfold exposure deficit
  rw [mul_div_assoc]
  exact eq_sub_of_add_eq h

end Kasumi.Impact.Film.Release
#print axioms Kasumi.Impact.Film.Release.plateau_mass
#print axioms Kasumi.Impact.Film.Release.uptake_bound
#print axioms Kasumi.Impact.Film.Release.exposure_bounds
#print axioms Kasumi.Impact.Film.Release.exposure_pos
#print axioms Kasumi.Impact.Film.Release.late_duration
#print axioms Kasumi.Impact.Film.Release.water_duration
#print axioms Kasumi.Impact.Film.Release.steel_duration
#print axioms Kasumi.Impact.Film.Release.duration_one
