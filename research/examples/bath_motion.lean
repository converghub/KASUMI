import bath_residual
import shear_kinematics

noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory
open Kasumi.Antiplane


open Kasumi.Coupled Kasumi.Release

/-- Right trace at a sliding face. The exterior carries no shear.
The clock extension affects only times outside the experiment. -/
def label (X : ℝ) : Idx × ℝ :=
  if X < -0.5 then (0,(X+2.5)/2) else if X < 0 then (2,1+2*X) else (4,X)

def tangent (u : Flow) (t X : ℝ) :=
  let i := (label X).1
  let y := (label X).2
  if X ∈ Icc (-2.5:ℝ) 1 then
    speed (u i (clip t) y) (u (flipRay i) (clip t) (1-y))
  else 0

def placement (d : Branch) (u : Flow) (t : ℝ) :=
  Transmission.layered (trajectory d t) (displacement (tangent u) t) 1

variable {u v : Flow} {e t X : ℝ}

theorem label_mem (hx : X ∈ Icc (-2.5:ℝ) 1) : (label X).2 ∈ slab := by
  unfold label
  split_ifs <;> simp only [slab,mem_Icc] <;> constructor <;> linarith [hx.1,hx.2]

theorem unclip (ht : t ∈ slab) : clip t = t := by
  rw [clip,min_eq_right ht.2,max_eq_right ht.1]

theorem tangent_cont (hc : ∀ i, Box 0 1 1 (u i)) (X : ℝ) :
    Continuous (fun t => tangent u t X) := by
  have hc' (i : Idx) {y : ℝ} (hy : y ∈ slab) : Continuous (fun t => u i (clip t) y) :=
    (hc i).comp_continuous
      ((continuous_subtype_val.comp clipAt_cont).prodMk continuous_const)
      (fun t => ⟨clipped t,hy⟩)
  by_cases hx : X ∈ Icc (-2.5:ℝ) 1
  · have hy := label_mem hx
    simp only [tangent,if_pos hx,speed]
    exact ((hc' _ hy).add (hc' _ (y := 1-(label X).2)
      ⟨sub_nonneg.mpr hy.2,sub_le_self _ hy.1⟩)).div_const _
  · simp only [tangent,if_neg hx]
    exact continuous_const

theorem placement_velocity (d : Branch) (hc : ∀ i, Box 0 1 1 (u i)) (t : ℝ) (P : Vec) :
    HasDerivAt (fun s => placement d u s P 1) (tangent u t (P 0)) t := by
  have hh := tangent_cont hc (P 0)
  have hd := intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable 0 t)
    hh.stronglyMeasurable.stronglyMeasurableAtFilter (hh.continuousAt (x := t))
  simpa [placement,Transmission.layered,Pi.single_apply,displacement] using hd.const_add (P 1)

theorem moving_layers (d : Branch) (u : Flow) (ht : t ∈ slab) :
    Function.Injective (placement d u t) ∧
    ∀ P : Vec, P 0 = edge → placement d u t P 0 = surfaceAt d t := by
  constructor
  · have he : placement d u t = Transmission.layered (trajectory d t)
        (fun X => displacement (tangent u) t X / t) t := by
      funext P
      unfold placement Transmission.layered
      by_cases h : t = 0
      · simp [h,displacement]
      · rw [one_mul,mul_div_cancel₀ _ h]
    rw [he]
    exact no_collision d _ ht
  · intro P h
    simp [placement,Transmission.layered,Pi.single_apply,h,material_surface d ht]

theorem motion_error (d : Branch) (hc : ∀ i, Box 0 1 1 (u i))
    (hd : ∀ i, Box 0 1 1 (v i)) (he : Near u v e) (ht : t ∈ slab) (P : Vec) :
    |placement d u t P 1-placement d v t P 1| ≤ t*e := by
  have hz : 0 ≤ e := (abs_nonneg _).trans (he 0 t ht t ht)
  have hk := integral_error (e := e) ht.1
    ((tangent_cont hc (P 0)).intervalIntegrable 0 t (μ := volume))
    ((tangent_cont hd (P 0)).intervalIntegrable 0 t (μ := volume)) (by
      intro s _
      by_cases hx : P 0 ∈ Icc (-2.5:ℝ) 1
      · simp only [tangent,if_pos hx]
        exact (observable_error he (label (P 0)).1 (clipped s) (label_mem hx)).1
      · simpa only [tangent,if_neg hx,sub_zero,abs_zero] using hz)
  simpa [placement,Transmission.layered,Pi.single_apply,displacement] using hk

end Kasumi.Bath
end
#print axioms Kasumi.Bath.label_mem
#print axioms Kasumi.Bath.unclip
#print axioms Kasumi.Bath.tangent_cont
#print axioms Kasumi.Bath.placement_velocity
#print axioms Kasumi.Bath.moving_layers
#print axioms Kasumi.Bath.motion_error
