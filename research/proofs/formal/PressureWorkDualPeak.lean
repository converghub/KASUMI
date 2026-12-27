import PressureWorkSaddle

/-! The maximum of two endpoint quadratics in one candidate pressure is a global upper bound. The pressure in a saddle pair attains it. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g k : Mesh V E) (hs : SameLayout g k) (hw : g.w=k.w)
  {u : Vec E} (p : Vec V) (f : Vec E) {z : Vec V}

def worstTrial (u : Vec E) (p z : Vec V) (f : Vec E) :=
  max (error g u p f z) (error k u p f z)

theorem trial_value (u : Vec E) (z : Vec V) :
    error g u p f z=offset g u p f-variation g u p (z-p)/2 := by
  have he := primal g u p (z-p)
  rw [add_sub_cancel] at he
  rw [error,offset,defect_work]
  linarith only [he]

include hs hw

theorem plane_trial (u : Vec E) (z : Vec V) (b t : ℝ) :
    planeAt g k u p f (fun _ => z) b t =
      (1-t)*error g u p f z+t*error k u p f z := by
  rw [trial_value,trial_value,←fixed_offset g k hs hw,planeAt]
  ring

theorem rise (u : Vec E) (z : Vec V) :
    error k u p f z-error g u p f z=rate g k p z := by
  rw [trial_value,trial_value,←fixed_offset g k hs hw]
  have hr := storage_rate g k hs hw u p (fun _ => z) 0
  unfold slopeAt at hr
  unfold rate
  linarith only [hr]

theorem whole_cap (u : Vec E) (z : Vec V) {t : ℝ} (ht : t ∈ Domain) :
    workAt g k u p f t ≤ worstTrial g k u p z f := by
  have hg := plane_gap g k hs hw u p f (fun _ => z) 0 t ht
  rw [plane_trial g k hs hw] at hg
  have hh := div_nonneg
    (energy_nn (interpolate g k ht) (z-solution (interpolate g k ht) u 0)) zero_le_two
  have h₀ := mul_le_mul_of_nonneg_left (le_max_left (error g u p f z)
    (error k u p f z)) (sub_nonneg.mpr ht.2)
  have h₁ := mul_le_mul_of_nonneg_left (le_max_right (error g u p f z)
    (error k u p f z)) ht.1
  unfold worstTrial
  linarith only [hg,hh,h₀,h₁]

theorem attains {b : ℝ} {hb : b ∈ Domain} (hz : SupportAt g k u p hb z) :
    worstTrial g k u p z f=workAt g k u p f b := by
  have hg := plane_gap g k hs hw u p f (fun _ => z) b b hb
  rw [plane_trial g k hs hw,any_gauge _ u hz.1 (solved ..)] at hg
  have hr := congrArg (fun x => b*x) (rise g k hs hw p f u z)
  dsimp only at hr
  exact le_antisymm (max_le (by linarith only [hr,hg,hz.2.1])
    (by linarith only [hr,hg,hz.2.2,rise g k hs hw p f u z])) (whole_cap g k hs hw p f u z hb)

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.trial_value
#print axioms Kasumi.PressureWork.plane_trial
#print axioms Kasumi.PressureWork.rise
#print axioms Kasumi.PressureWork.whole_cap
#print axioms Kasumi.PressureWork.attains
