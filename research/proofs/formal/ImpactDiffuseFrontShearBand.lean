import ImpactDiffuseFrontShearVariation
import ImpactDiffuseFrontShearBox

/-!
The surface heat in the physical detector is exactly the lateral integral of the one-sided
calorimetric rate, for every admissible material and wave pair. Incident time and depth each
span one unit.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

open Calorimetry Flow

variable (D : Regime) (P : Waves) (G : Plane → ℝ) (a b : ℝ)

theorem front_rate (e : Face Unit) :
    front (loads (DiffuseFront.experiment D) G) e = frontHeat D G (point e 2) := by
  simp only [front,Fintype.sum_unique,loads,alter,DiffuseFront.experiment,debit,
    DiffuseFront.sites,abs_of_pos D.m_pos,indicator_of_mem (unseen D (point e 2)).1,
    move,loading,rates,Flow.physical,one_mul,frontHeat]

theorem lateral (f : ℝ → ℝ) (ha : a ≤ b) :
    area (Curved.shock D.speed) (fun y => f (y 1)) (DiffuseFront.sensor D a b).φ =
      ∫ u in a..b, f u := by
  have he (y : Vec) : f (y 1)*(DiffuseFront.sensor D a b).φ (face (Curved.shock D.speed) y) =
      (band a b).indicator (fun z => f (z 1)) y := by
    rw [window_trace]
    by_cases h : y ∈ band a b <;> simp [h]
  have hb : (∫ y in band a b, f (y 1)) = ∫ u in Icc a b, f u := by
    have h := box_product 0 1 a b 0 1 (fun _ => 1) f (fun _ => 1)
    simpa only [one_mul,mul_one,setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc,
      sub_zero,ENNReal.ofReal_one,ENNReal.toReal_one] using h
  simp only [area,he,integral_indicator
    (show MeasurableSet (band a b) from measurableSet_Icc),hb,
    integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le ha]

theorem band_integral (ha : a ≤ b) :
    Calorimetry.shock (experiment D P) G (sensor D P a b).φ = ∫ u in a..b, frontHeat D G u := by
  rw [heat_same]
  change surface (DiffuseFront.mesh D) (front (loads (DiffuseFront.experiment D) G))
    (DiffuseFront.sensor D a b).φ = _
  rw [DiffuseFront.mesh,surface_split,surface_leaf,surface_leaf,zero_add,zero_add]
  simp only [Function.comp_def,front_rate,point,meet,Curved.shock_face]
  exact lateral D a b (frontHeat D G) ha

variable {D G} (hg : Common D.toMedium G)

include hg in
theorem band_total (ha : a ≤ b) :
    Flow.work (mesh D P) (loads (experiment D P) G) (sensor D P a b).φ +
      Calorimetry.shock (experiment D P) G (sensor D P a b).φ = D.input*(b-a) := by
  have h := ((hg D rfl P).accounts (sensor D P a b)).2.2
  rw [thermal_input,max_eq_left (sub_nonneg.mpr ha),Fin.sum_univ_succ] at h
  simp only [inactive,Finset.sum_const_zero,add_zero] at h
  exact h.symm

include hg in
theorem band_lower (ha : a ≤ b) :
    (b-a)*(D.heating/4) ≤ Calorimetry.shock (experiment D P) G (sensor D P a b).φ := by
  rw [band_integral _ _ _ _ _ ha]
  have h := intervalIntegral.integral_mono_on (μ:=volume) ha intervalIntegrable_const
    ((regular_heat hg).intervalIntegrable _ _) (fun y _ => (lower_heat hg y).le)
  rwa [intervalIntegral.integral_const,smul_eq_mul] at h

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.front_rate
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.lateral
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.band_integral
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.band_total
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.band_lower
