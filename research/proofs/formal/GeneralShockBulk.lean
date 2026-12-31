import GeneralShockField

/-! The longitudinal derivatives vanish on each side. The transverse
momentum flux is the constant pressure even when vorticity is present. -/
noncomputable section
namespace Kasumi.General.Shock
open Coupled Finset

variable (f : Profile) (s r v h : ℝ) (x : X)

theorem stationary (t : ℝ) : f.a (ray 0 x t) = f.a x := by
  apply f.transverse <;> simp +decide [ray, basis, Pi.single_apply]

theorem longitudinal (t : ℝ) : f.a (ray 1 x t) = f.a x := by
  apply f.transverse <;> simp +decide [ray, basis, Pi.single_apply]

theorem continuity : divergence (field f s r v h).mass x = 0 := by
  refine sum_eq_zero fun k _ => Coupled.Shear.unchanged ((regular f s r v h x).m k) ?_
  intro t
  cases k using Fin.cases with
  | zero => simp [Bulk.Field.mass, field, stationary]
  | succ j =>
    simp only [Bulk.Field.mass, Fin.cases_succ]
    fin_cases j <;> simp +decide [field, longitudinal]

theorem impulse (i : Axis) : divergence ((field f s r v h).momentum i) x = 0 := by
  refine sum_eq_zero fun k _ => Coupled.Shear.unchanged ((regular f s r v h x).p i k) ?_
  intro t
  cases k using Fin.cases with
  | zero => simp [Bulk.Field.momentum, Bulk.Field.mass, Bulk.Field.traction, field, stationary]
  | succ j =>
    simp only [Bulk.Field.momentum, Bulk.Field.mass, Bulk.Field.traction,
      Fin.cases_succ, stress]
    fin_cases j <;> simp +decide [field, longitudinal]

theorem thermal : (point f s r v h x).thermalRate = 0 := by
  change divergence (field f s r v h).thermal x = 0
  refine sum_eq_zero fun k _ => Coupled.Shear.unchanged ((regular f s r v h x).u k) ?_
  intro t
  cases k using Fin.cases with
  | zero => simp [Bulk.Field.thermal, Bulk.Field.mass, field, stationary]
  | succ j =>
    simp only [Bulk.Field.thermal, Bulk.Field.mass, Fin.cases_succ]
    fin_cases j <;> simp +decide [field, longitudinal]

theorem trace_zero : trace ((field f s r v h).grad x) = 0 := by
  refine sum_eq_zero fun i _ => Coupled.Shear.unchanged ((regular f s r v h x).velocity i) ?_
  intro t
  fin_cases i <;> simp +decide [field, longitudinal]

theorem compression : (point f s r v h x).compression = 0 := by
  simp only [Bulk.Point.compression, point, Bulk.Field.compression, trace_zero, mul_zero]

theorem viscous : (point f s r v h x).viscous = 0 := by
  simp [Bulk.Point.viscous, point, Bulk.Field.viscous, field, contract]

theorem laws (hr : 0 < r) : (point f s r v h x).Laws := by
  refine Bulk.Point.laws_of_heat (regular f s r v h x)
    (div_pos hr (pow_pos (f.pos x) 2)) (continuity f s r v h x)
    (impulse f s r v h x) ?_ ?_ ?_
  · intro a
    change divergence ((field f s r v h).column a) x = 0
    rw [column_zero]
    simp [divergence, dx]
  · intro i a
    simp [point, field, Bulk.Field.advect, Bulk.Field.dF, stretch, dx]
  · rw [thermal, compression, viscous]
    simp [point, Bulk.dot]

end Kasumi.General.Shock
#print axioms Kasumi.General.Shock.stationary
#print axioms Kasumi.General.Shock.longitudinal
#print axioms Kasumi.General.Shock.continuity
#print axioms Kasumi.General.Shock.impulse
#print axioms Kasumi.General.Shock.thermal
#print axioms Kasumi.General.Shock.trace_zero
#print axioms Kasumi.General.Shock.compression
#print axioms Kasumi.General.Shock.viscous
#print axioms Kasumi.General.Shock.laws
