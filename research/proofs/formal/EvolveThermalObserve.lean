import EvolveThermal

/-! The aggregate currents agree as functions on all of space-time.
Consequently a deterministic estimate can use every aggregate test and
every eight-channel reading and still incurs the same lower bound. -/
noncomputable section
namespace Kasumi.General.Thermal
open Coupled MeasureTheory

variable (u v : Scalar)

theorem lift_thermal_sum :
    (lift u).sumCurrent Bulk.Field.thermal = (lift v).sumCurrent Bulk.Field.thermal := by
  funext c k x
  cases k using Fin.cases with
  | zero =>
    simp [Flow.sumCurrent, lift, Bulk.Field.thermal, Bulk.Field.mass, liftField,
      Fin.sum_univ_three, base, direction]
    ring
  | succ j => simp [Flow.sumCurrent, lift, Bulk.Field.thermal, Bulk.Field.mass, liftField]

theorem lift_total_sum :
    (lift u).sumCurrent Bulk.Field.total = (lift v).sumCurrent Bulk.Field.total := by
  funext c k x
  simpa only [Flow.sumCurrent, lift, lift_total_eq] using
    congrFun (congrFun (congrFun (lift_thermal_sum u v) c) k) x

theorem lift_snapshot : (lift u).snapshot = (lift v).snapshot := by
  rw [Flow.snapshot, Flow.snapshot, lift_total_sum u v, lift_thermal_sum u v]
  rfl

theorem lift_term (φ : Scalar) (k : Slot) :
    (lift u).term φ k = (lift v).term φ k := by
  rw [Flow.term, Flow.term, lift_thermal_sum u v]
  rfl

theorem lift_outflow (φ : Scalar) :
    (lift u).outflow φ = (lift v).outflow φ :=
  Finset.sum_congr rfl fun j _ => lift_term u v φ j.succ

theorem lift_reversible (φ : Scalar) : (lift u).reversible φ = 0 := by
  simp only [Flow.reversible, Geometry.body, lift_compression, zero_mul, integral_zero,
    Finset.sum_const_zero, zero_add]
  simp [Geometry.sheet, lift, geometry]

theorem lift_eight (φ : Scalar) (d : Readouts) :
    (lift u).eight φ d = (lift v).eight φ d := by
  have hv (w : Scalar) (b : Bool) : (lift w).visc b = 0 := by
    funext c x
    simp [Flow.visc, loss, lift_viscous]
  have hd (w : Scalar) : (lift w).drag = 0 := by
    funext c x
    simp [Flow.drag, dragAt, workAt, lift]
  simp only [Flow.eight, Flow.growth, lift_term u v, hv, hd]
  simp [Geometry.sheet, lift, geometry]

structure SameObservations (p q : Flow Unit Empty Axis) : Prop where
  data : ∀ x ∈ box, x 0 = 0 ∨ lateral x → ∀ i, values p x i = values q x i
  currents : p.snapshot = q.snapshot
  outflow : ∀ φ, p.outflow φ = q.outflow φ
  reversible : ∀ φ, p.reversible φ = q.reversible φ
  eight : ∀ φ d, p.eight φ d = q.eight φ d

theorem same_observations (hu : Problem (lift u)) (hv : Problem (lift v)) :
    SameObservations (lift u) (lift v) where
  data _ hx hz := same_data hu hv hx hz
  currents := lift_snapshot u v
  outflow := lift_outflow u v
  reversible φ := by rw [lift_reversible, lift_reversible]
  eight := lift_eight u v

theorem observation_lower (estimate : Flow Unit Empty Axis → Scalar)
    (stable : ∀ p q, Problem p → Problem q → SameObservations p q → estimate p = estimate q)
    {R : ℝ} (good : ∀ p, Problem p → ∀ᵐ x ∂volume.restrict box,
      |estimate p x - (p.field () 0).e x| ≤ R) : 1/2 ≤ R := by
  apply essential_lower (estimate (flow false))
  intro b
  have he := stable _ _ (problem false) (problem b)
    (same_observations _ _ (problem false) (problem b))
  rw [he]
  exact good _ (problem b)

end Kasumi.General.Thermal
#print axioms Kasumi.General.Thermal.lift_thermal_sum
#print axioms Kasumi.General.Thermal.lift_total_sum
#print axioms Kasumi.General.Thermal.lift_snapshot
#print axioms Kasumi.General.Thermal.lift_term
#print axioms Kasumi.General.Thermal.lift_outflow
#print axioms Kasumi.General.Thermal.lift_reversible
#print axioms Kasumi.General.Thermal.lift_eight
#print axioms Kasumi.General.Thermal.same_observations
#print axioms Kasumi.General.Thermal.observation_lower
