import ImpactLensExactLimit

/-! Convergence of the explicit inverse along the rational sequence. No approximate inversion or conditioning oracle is used. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface


open scoped Topology

abbrev Triple := ℝ × ℝ × ℝ
def atTrial (n : ℕ) : Triple := ((trial n).h,(trial n).a,(trial n).b)
def ideal : Triple := (0,cutLow,cutHigh)
def atPoints (x : Triple) := coeff x.1 x.2.1 x.2.2

theorem converge : Tendsto atTrial atTop (𝓝 ideal) :=
  width_limit.prodMk_nhds (lower_limit.prodMk_nhds upper_limit)

theorem param (n : ℕ) : atPoints (atTrial n) = embed (geometry (trial n)) :=
  cast_coeff _ _ _

theorem continuous_det : Continuous (fun x => determinant (atPoints x)) := by
  simp only [determinant,atPoints,coeff]
  fun_prop

theorem unobstructed : determinant (atPoints ideal) ≠ 0 := by
  rw [show atPoints ideal = limitMatrix from parameter_limit]
  exact det_limit_ne

theorem continuous_drag (j : Fin 5) : Continuous (fun x => dragRow (atPoints x) j) := by
  fin_cases j <;> simp [dragRow,row,atPoints,coeff] <;> fun_prop

theorem continuous_fluid (j : Fin 5) : Continuous (fun x => fluidRow (atPoints x) j) := by
  fin_cases j <;> simp [fluidRow,row,atPoints,coeff] <;> fun_prop

theorem continuous_solid (j : Fin 5) : Continuous (fun x => solidRow (atPoints x) j) := by
  fin_cases j <;> simp [solidRow,row,atPoints,coeff] <;> fun_prop

theorem continuous_rows (i j : Fin 5) :
    ContinuousAt (fun x => decodeRows (atPoints x) 0 i j) ideal := by
  have hd := (continuous_drag j).continuousAt.div continuous_det.continuousAt unobstructed
  have hf := (continuous_fluid j).continuousAt.div continuous_det.continuousAt unobstructed
  have hs := (continuous_solid j).continuousAt.div continuous_det.continuousAt unobstructed
  fin_cases i
  · exact continuousAt_const
  · exact hd
  · exact hf
  · exact hs
  exact (((continuousAt_const (y:=-shockRow (0:ℝ) j)).sub hd).sub hf).sub hs

theorem cost_limit (i : Fin 5) :
    Tendsto (fun n => massCost (atPoints (atTrial n)) 0 i) atTop (𝓝 (massCost limitMatrix 0 i)) := by
  rw [←show atPoints ideal = limitMatrix from parameter_limit]
  exact tendsto_finset_sum _ fun j _ => ((continuous_rows i j).tendsto.comp converge).abs

theorem gap_limit :
    Tendsto (fun n => (clearance (trial n) : ℝ)) atTop (𝓝 (2/contrast-2)) := by
  have h : Tendsto (fun n => peak (atPoints (atTrial n))) atTop (𝓝 (peak limitMatrix)) :=
    ((cost_limit 1).max (cost_limit 2)).max ((cost_limit 3).max (cost_limit 4))
  simpa only [clearance,Rat.cast_sub,Rat.cast_ofNat,cast_peak,param,limiting_peak] using h.sub_const 2

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.converge
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.param
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.continuous_det
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.unobstructed
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.continuous_drag
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.continuous_fluid
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.continuous_solid
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.continuous_rows
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.cost_limit
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.gap_limit
