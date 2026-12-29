import ImpactCylinderRimStorage
import ImpactCylinderRimProduct
import ImpactRelaxCertificate

/-! Normalize the drag subproblem with the actual moving-cell mass. The
relaxation mode integrates the full interstream drag contribution. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

open Control

def massLine (z : ℝ) := (Ioo (-1) 1).indicator
  (fun q => if q ≤ 0 then Rail.density r false else Rail.density r true) z
def powerTime (r : Rig) (T : ℝ) :=
  (Ioo 0 T).indicator (fun t => 2 * Rail.drift r.d t ^ 2)

theorem mean_mass : (∫ z, massLine r z) = Rail.density r false + Rail.density r true := by
  let a := Rail.density r false
  let b := Rail.density r true
  have he : massLine r = (Ioc (-1) 0).indicator (fun _ => a) +
      (Ioo 0 1).indicator (fun _ => b) := by
    funext z
    simp only [massLine,Set.indicator,mem_Ioo,mem_Ioc,Pi.add_apply]
    by_cases hz : z ≤ 0
    · simp [hz,not_lt.mpr hz,show z < 1 by linarith,a]
    have h := not_le.mp hz
    simp [hz,h,show -1 < z by linarith,b]
  have hi : Integrable ((Ioc (-1:ℝ) 0).indicator (fun _ => a)) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const.mpr (Or.inr measure_Ioc_lt_top))
  have hj : Integrable ((Ioo (0:ℝ) 1).indicator (fun _ => b)) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const.mpr (Or.inr measure_Ioo_lt_top))
  rw [he]
  simp only [Pi.add_apply]
  rw [integral_add hi hj,integral_indicator measurableSet_Ioc,
    integral_indicator measurableSet_Ioo,setIntegral_const,setIntegral_const,
    Real.volume_real_Ioc,Real.volume_real_Ioo]
  norm_num [a,b]

theorem drag_power (d : Rail.Drive) (z : ℝ) :
    HasDerivAt (fun s => -(Rail.drift d s ^ 2)) (2 * Rail.drift d z^2) z := by
  unfold Rail.drift
  apply ((((hasDerivAt_id' z).neg.exp.const_mul d.W).pow 2).neg).congr_deriv
  ring

theorem drag_time {T : ℝ} (hT : 0 < T) :
    (∫ z, powerTime r T z) = r.d.W^2 - Rail.drift r.d T^2 := by
  have h : Continuous (fun t => 2 * Rail.drift r.d t^2) := by
    unfold Rail.drift
    fun_prop
  rw [powerTime,integral_indicator measurableSet_Ioo,←integral_Ioc_eq_integral_Ioo,
    ←intervalIntegral.integral_of_le hT.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => drag_power r.d z)
      (h.intervalIntegrable _ _)]
  simp [Rail.drift]
  ring

variable {r c} {T a b : ℝ}

theorem vertical_drag (r : Rig) (f : Profile) (j : Bool) (x : X) :
    Coupled.drag (select (Rail.stack r f j) x) x = if x 2 ≤ 0 then 0
      else 2 * Rail.density r j * Rail.drift r.d (x 0)^2 := by
  simp only [Rail.stack,Rail.top,select,Rail.plane_level,sub_nonpos]
  by_cases hy : x 2 ≤ 0
  · rw [if_pos hy,if_pos hy]
    exact (Rail.air_rates r f j x).1
  rw [if_neg hy,if_neg hy]
  split
  · exact Rail.layer_drag r false j x
  exact Rail.layer_drag r true j x

theorem drag_point (c : Arc) (hD : r.D = 0) (x : X) :
    bulk (Rail.mesh r f) Coupled.drag x * Control.unit (slab 0 T (sides r c T a b)) x =
      powerTime r T (x 0) * ((Ioo a b).indicator (fun _ => (1 : ℝ)) (x 3) *
        (massLine r (x 1) * (Ioo 0 2).indicator (fun _ => (1 : ℝ)) (x 2))) := by
  have hw : bulk (Rail.mesh r f) Coupled.drag x =
      if x 1 ≤ 0 then Coupled.drag (select (Rail.stack r f false) x) x
      else Coupled.drag (select (Rail.stack r f true) x) x := by
    simp only [bulk,Rail.mesh,select,Curved.shock_level,hD,zero_mul,sub_zero]
    split <;> rfl
  rw [hw,vertical_drag,vertical_drag]
  have hs : x ∈ cell (slab 0 T (sides r c T a b)) ↔
      x 0 ∈ Ioo 0 T ∧ x 1 ∈ Ioo (-1) 1 ∧ x 2 ∈ Ioo (-2-c.R) 2 ∧ x 3 ∈ Ioo a b := by
    simp [sides,slab,box,cell,after_eq,before_eq,hD,and_assoc]
  by_cases ht : x 0 ∈ Ioo 0 T
  · by_cases hx : x 1 ∈ Ioo (-1) 1
    · by_cases hz : x 3 ∈ Ioo a b
      · by_cases hy : x 2 ∈ Ioo 0 2
        · have hh : x 2 ∈ Ioo (-2-c.R) 2 := ⟨by linarith [hy.1,c.radius],hy.2⟩
          rw [Control.unit,indicator_of_mem (hs.mpr ⟨ht,hx,hh,hz⟩),powerTime,
            indicator_of_mem ht,indicator_of_mem hz,massLine,indicator_of_mem hx,
            indicator_of_mem hy,if_neg (not_le.mpr hy.1),if_neg (not_le.mpr hy.1)]
          split <;> ring
        rw [indicator_of_not_mem hy,mul_zero,mul_zero,mul_zero]
        by_cases h₁ : x 2 ≤ 0
        · simp [h₁]
        have h₂ : x ∉ cell (slab 0 T (sides r c T a b)) :=
          fun h => hy ⟨not_le.mp h₁,(hs.mp h).2.2.1.2⟩
        simp [Control.unit,h₂]
      have h₂ := mt (fun h => (hs.mp h).2.2.2) hz
      simp [Control.unit,h₂,hz]
    have h₂ := mt (fun h => (hs.mp h).2.1) hx
    simp [Control.unit,h₂,massLine,hx]
  have h₂ := mt (fun h => (hs.mp h).1) ht
  simp [Control.unit,h₂,powerTime,ht]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.mean_mass
#print axioms Kasumi.Impact.Atlas.Cylinder.drag_power
#print axioms Kasumi.Impact.Atlas.Cylinder.drag_time
#print axioms Kasumi.Impact.Atlas.Cylinder.vertical_drag
#print axioms Kasumi.Impact.Atlas.Cylinder.drag_point
