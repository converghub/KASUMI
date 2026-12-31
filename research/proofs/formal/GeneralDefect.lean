import GeneralBulkBounds
import GeneralHeat

/-! A computable balance defect for fields which need not solve any
of the seventeen conservative equations. -/
noncomputable section
namespace Kasumi.General
open Coupled MeasureTheory Finset

variable {C E I : Type*} [MeasurableSpace E] [Fintype I] (p : Flow C E I)

def Flow.volumeError (c : C) (x : X) :=
  ∑ i, (p.atPoint c x i).defect

def Flow.surfaceError (s : E) :=
  ∑ i, ((p.face s i).thermalJump -
    ((p.face s i).compression + (p.face s i).shock + (p.face s i).slip))

structure Reconstruction [Fintype C] : Prop where
  geometry : Variation p.geo
  currents : ∀ i, Smooth (p.current i Bulk.Field.thermal)
  regular : ∀ c, ∀ᵐ x ∂volume.restrict (p.geo.cell c),
    (∀ i, (p.atPoint c x i).Regular) ∧
    Paired (p.transfer c x) ∧ ∑ i, p.input c x i = 0

theorem bulk_error (c : C) (x : X)
    (hr : ∀ i, (p.atPoint c x i).Regular) (ha : Paired (p.transfer c x))
    (he : ∑ i, p.input c x i = 0) :
    ∑ i, (p.atPoint c x i).thermalRate =
      p.compression c x + p.drag c x + p.visc false c x + p.visc true c x +
      p.volumeError c x := by
  have hv : (∑ i, (p.atPoint c x i).viscous) = p.visc false c x + p.visc true c x := by
    rw [Flow.visc, Flow.visc, loss, loss, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases p.solid c i <;> simp
  have ee : ∑ i, (p.atPoint c x i).energyInput = 0 := he
  have ff (i : I) : (p.atPoint c x i).force = actionAt (p.transfer c x) i := rfl
  simp only [Bulk.Point.residual (hr _), ff, sum_sub_distrib, sum_add_distrib, ee, hv,
    Flow.volumeError, Flow.compression, Flow.drag, drag_formula ha]
  ring

theorem face_error (s : E) :
    p.geo.jump (p.sumCurrent Bulk.Field.thermal) s =
      p.press s + p.shock s + p.slip s + p.surfaceError s := by
  rw [sum_jump]
  simp only [Flow.press, Flow.shock, Flow.slip, Flow.surfaceError, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [add_sub_cancel]
  simp only [Face.Pair.thermalJump, Flow.face, ← normal_thermal]
  rfl

variable [Fintype C] {p} {φ : Scalar}

theorem reconstruction_law (h : Reconstruction p) (t : Test p.geo.zone φ) :
    p.growth φ + p.outflow φ =
    p.geo.body φ (fun c x => p.compression c x + p.drag c x +
      p.visc false c x + p.visc true c x + p.volumeError c x) +
    p.geo.sheet φ (fun s => p.press s + p.shock s + p.slip s + p.surfaceError s) := by
  rw [← split_action]
  refine weak_equation h.geometry t (sum_smooth p h.currents) ?_
    (Filter.Eventually.of_forall (face_error p))
  intro c
  filter_upwards [h.regular c] with x hx
  rw [sum_rate p h.currents]
  exact bulk_error p c x hx.1 hx.2.1 hx.2.2

def Flow.imbalance (p : Flow C E I) (φ : Scalar) :=
  p.growth φ + p.outflow φ - p.reversible φ -
    (p.geo.sheet φ p.shock + p.geo.body φ p.drag + p.geo.body φ (p.visc false) +
      p.geo.body φ (p.visc true) + p.geo.sheet φ p.slip)

theorem imbalance_identity (h : Reconstruction p) (t : Test p.geo.zone φ)
    (q : FiniteHeat p φ) (v : p.geo.bulkOK φ p.volumeError)
    (s : p.geo.areaOK φ p.surfaceError) :
    p.imbalance φ = p.geo.body φ p.volumeError + p.geo.sheet φ p.surfaceError := by
  have vol : p.geo.body φ (fun c x => p.compression c x + p.drag c x +
      p.visc false c x + p.visc true c x + p.volumeError c x) =
      p.geo.body φ (fun c x => p.compression c x + p.drag c x +
      p.visc false c x + p.visc true c x) + p.geo.body φ p.volumeError := by
    simp only [Geometry.body, ← sum_add_distrib, add_mul]
    refine sum_congr rfl fun c _ => integral_add
      ((((q.compression c).add'' (q.drag c)).add'' (q.visc false c)).add'' (q.visc true c)) (v c)
  have surf : p.geo.sheet φ (fun a => p.press a + p.shock a + p.slip a + p.surfaceError a) =
      p.geo.sheet φ (fun a => p.press a + p.shock a + p.slip a) + p.geo.sheet φ p.surfaceError := by
    simp only [Geometry.sheet, add_mul]
    exact integral_add ((q.press.add'' q.shock).add'' q.slip) s
  rw [Flow.imbalance, reconstruction_law h t, vol, surf, bulk_integrals q, surface_integrals q,
    Flow.reversible]
  ring

end Kasumi.General
#print axioms Kasumi.General.bulk_error
#print axioms Kasumi.General.face_error
#print axioms Kasumi.General.reconstruction_law
#print axioms Kasumi.General.imbalance_identity
