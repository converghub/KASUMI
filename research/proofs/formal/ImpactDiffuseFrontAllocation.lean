import ImpactDiffuseFrontWindow

/-!
Exact quantitative balance in a compact window, with the four other heating channels
identically zero.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Calorimetry Flow

variable (D : Regime) (a b : ℝ)

theorem surface_band (k : ℝ) :
    surface (mesh D) (fun _ => k) (sensor D a b).φ = k * max (b-a) 0 := by
  rw [mesh,surface_split,surface_leaf,surface_leaf,zero_add,zero_add,area]
  simp only [Function.comp_def,window_trace,integral_const_mul]
  rw [integral_indicator (show MeasurableSet (band a b) from measurableSet_Icc),
    setIntegral_const,smul_eq_mul,mul_one,Measure.real,volume_band,ENNReal.toReal_ofReal']

theorem no_component (V : State Unit → Scalar) (h : ∀ j, V (region D j) = 0) (φ : Scalar) :
    component (mesh D) V φ = 0 := by
  have hv : bulk (mesh D) V = 0 := by
    funext x
    simp only [mesh,bulk,select]
    split <;> rw [h]
  rw [component,hv]
  simp [volumeTerm]

theorem base_work : Flow.work (mesh D) (loading D) (sensor D a b).φ = D.work * max (b-a) 0 := by
  have hp : pressure (loading D) = fun _ => D.work := by
    funext e
    simp [pressure,loading,rates,physical]
  rw [Flow.work,hp,no_component D _ (fun j => (no_sources D j).1),zero_add,surface_band]

theorem base_heats :
    heats (mesh D) (loading D) (sensor D a b).φ = ![D.heating * max (b-a) 0,0,0,0,0] := by
  have hs : front (loading D) = fun _ => D.heating := by
    funext e
    simp [front,loading,rates,physical]
  have hq : sliding (loading D) = 0 := by
    funext e
    simp [sliding,loading,rates,physical]
  rw [heats,hs,hq,surface_zero,surface_band,no_component D drag (fun j => (no_sources D j).2.1),
    no_component D fluid (fun j => (no_sources D j).2.2.1),
    no_component D solid (fun j => (no_sources D j).2.2.2)]

theorem base_shock : Calorimetry.shock (experiment D) (energy D) (sensor D a b).φ =
    D.heating * max (b-a) 0 := by
  change Calorimetry.shock (experiment D) (experiment D).F _ = _
  rw [Calorimetry.shock,base_loads]
  exact congrFun (base_heats D a b) 0

theorem base_display : display (differential D a b) (energy D) = D.heating * max (b-a) 0 := by
  simp [display,differential,base_shock]

theorem thermal_input : physicalInput (mesh D) (sensor D a b).φ = D.input * max (b-a) 0 := by
  have h := (balance (base_observable (experiment D)) (sensor D a b)).2.1
  rw [base_loads] at h
  change physicalInput (mesh D) _ = Flow.work (mesh D) (loading D) _ + ∑ i, heats (mesh D) (loading D) _ i at h
  rw [h,base_work,base_heats]
  simp [Fin.sum_univ_succ,Regime.input]
  ring

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.surface_band
#print axioms Kasumi.Impact.Atlas.DiffuseFront.no_component
#print axioms Kasumi.Impact.Atlas.DiffuseFront.base_work
#print axioms Kasumi.Impact.Atlas.DiffuseFront.base_heats
#print axioms Kasumi.Impact.Atlas.DiffuseFront.base_shock
#print axioms Kasumi.Impact.Atlas.DiffuseFront.base_display
#print axioms Kasumi.Impact.Atlas.DiffuseFront.thermal_input
