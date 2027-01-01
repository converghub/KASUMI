import echo_drive
import echo_shock
import echo_mechanics

noncomputable section
namespace Kasumi.Echo
open Set MeasureTheory
open Kasumi.Bath


open Kasumi.Antiplane

variable {a b : Signal} {m t : ℝ}
def Close (a b : Signal) (m : ℝ) := ∀ s, |a.a s-b.a s| ≤ m

theorem primitive_error (he : Close a b m) (ht : t ∈ slab) :
    |primitive a t - primitive b t| ≤ m := by
  have hm := (abs_nonneg _).trans (he t)
  refine (integral_error ht.1 (a.cont.intervalIntegrable 0 t)
    (b.cont.intervalIntegrable 0 t) (fun x _ => he x)).trans ?_
  rw [sub_zero]
  exact mul_le_of_le_one_left hm ht.2

theorem foot_error (he : Close a b m) (ht : t ∈ slab) :
    |foot a 1 t - foot b 1 t| ≤ m/3 := by
  have hn : (0:ℝ) ≤ 1 := zero_le_one
  have hx := foot_mem b hn ht
  have hl := clock_lower a hn (foot a 1 t) (foot b 1 t)
  rw [clock_foot a hn] at hl
  have hv : t - clock a 1 (foot b 1 t) =
      primitive b (foot b 1 t) - primitive a (foot b 1 t) := by
    have hz := clock_foot b hn t
    unfold clock at *
    linarith only [hz]
  rw [hv,abs_sub_comm (primitive b _)] at hl
  linarith only [hl,primitive_error he ⟨hx.1,hx.2.trans ht.2⟩]

theorem front_error (he : Close a b m) (ht : t ∈ slab) :
    |front a t - front b t| ≤ m/3 := by
  have hh := foot_error he ht
  rwa [← incident_front,← incident_front,sub_sub_sub_cancel_left,abs_sub_comm] at hh

theorem shock_cont (a : Signal) : Continuous (shock a) :=
  (show Continuous (fun z => ∫ s in (0:ℝ)..z, generation (a.a s)) from
    continuous_iff_continuousAt.mpr (fun z => (integral_rate (generation_cont a) z).continuousAt)
  ).comp (foot_cont a zero_le_one)

theorem shock_error (he : Close a b m) (ht : t ∈ slab) :
    |shock a t - shock b t| ≤ 0.07*m := by
  have hm := (abs_nonneg _).trans (he t)
  have hu := foot_mem a zero_le_one ht
  have ha := integral_error (e := 0.05*m) hu.1
    ((generation_cont a).intervalIntegrable 0 _ (μ := volume))
    ((generation_cont b).intervalIntegrable 0 _)
    (fun x _ => (generation_lipschitz (a.range x) (b.range x)).trans
      (mul_le_mul_of_nonneg_left (he x) (by norm_num)))
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun r => generation (b.a r)) (a := foot b 1 t) (b := foot a 1 t) (C := 0.05)
    (fun s _ => by
      have hh := generation_range (b.range s)
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ generation (b.a s) by linarith only [hh.1])]
      exact hh.2)
  rw [Real.norm_eq_abs,← intervalIntegral.integral_interval_sub_left
    ((generation_cont b).intervalIntegrable 0 _) ((generation_cont b).intervalIntegrable 0 _)] at hb
  unfold shock
  refine (abs_sub_le _ (∫ r in (0:ℝ)..foot a 1 t, generation (b.a r)) _).trans ?_
  linarith only [ha,hb,foot_error he ht,hm,mul_le_of_le_one_left hm (hu.2.trans ht.2)]

end Kasumi.Echo
end
#print axioms Kasumi.Echo.primitive_error
#print axioms Kasumi.Echo.foot_error
#print axioms Kasumi.Echo.front_error
#print axioms Kasumi.Echo.shock_cont
#print axioms Kasumi.Echo.shock_error
