import GeneralWeak

/-! The thermal balance, with separate space and time tests. The numerical
readouts refer to the same thermal observable and window. -/
noncomputable section
namespace Kasumi.General
open Coupled MeasureTheory Finset

variable {C E I : Type*} [MeasurableSpace E] [Fintype I] [Fintype C]
  (p : Flow C E I) (φ : Scalar)

/-- The time and spatial parts of the distributional thermal observable. -/
def Flow.term (k : Slot) :=
  -(∑ c, ∫ x in p.geo.cell c, p.sumCurrent Bulk.Field.thermal c k x * dx k φ x)

def Flow.growth := p.term φ 0
def Flow.outflow := ∑ j : Axis, p.term φ j.succ
def Flow.reversible := p.geo.body φ p.compression + p.geo.sheet φ p.press

theorem split_action :
    p.geo.action φ (p.sumCurrent Bulk.Field.thermal) = p.growth φ + p.outflow φ := by
  unfold Geometry.action
  rw [sum_comm, ← sum_neg_distrib, Fin.sum_univ_succ]
  rfl

structure FiniteHeat : Prop where
  compression : p.geo.bulkOK φ p.compression
  drag : p.geo.bulkOK φ p.drag
  visc : ∀ b, p.geo.bulkOK φ (p.visc b)
  press : p.geo.areaOK φ p.press
  shock : p.geo.areaOK φ p.shock
  slip : p.geo.areaOK φ p.slip

variable {p φ}

theorem bulk_integrals (h : FiniteHeat p φ) :
    p.geo.body φ (fun c x => p.compression c x + p.drag c x +
      p.visc false c x + p.visc true c x) =
    p.geo.body φ p.compression + p.geo.body φ p.drag +
      p.geo.body φ (p.visc false) + p.geo.body φ (p.visc true) := by
  simp only [Geometry.body, ← sum_add_distrib, add_mul]
  refine sum_congr rfl fun c _ => ?_
  have a := h.compression c
  have b := h.drag c
  have f := h.visc false c
  have s := h.visc true c
  rw [integral_add ((a.add'' b).add'' f) s, integral_add (a.add'' b) f, integral_add a b]

omit [Fintype C] in
theorem surface_integrals (h : FiniteHeat p φ) :
    p.geo.sheet φ (fun s => p.press s + p.shock s + p.slip s) =
    p.geo.sheet φ p.press + p.geo.sheet φ p.shock + p.geo.sheet φ p.slip := by
  simp only [Geometry.sheet, add_mul]
  have a := h.press
  have b := h.shock
  have f := h.slip
  unfold Geometry.areaOK at a b f
  rw [integral_add (a.add'' b) f, integral_add a b]

theorem five_heat (h : Solution p) (t : Test p.geo.zone φ) (b : FiniteHeat p φ) :
    p.growth φ + p.outflow φ - p.reversible φ =
    p.geo.sheet φ p.shock + p.geo.body φ p.drag + p.geo.body φ (p.visc false) +
      p.geo.body φ (p.visc true) + p.geo.sheet φ p.slip := by
  rw [← split_action, heat_law h t, bulk_integrals b, surface_integrals b, Flow.reversible]
  ring

structure Readouts where
  space : ℝ
  time : ℝ
  stopped : ℝ

def Flow.eight (p : Flow C E I) (φ : Scalar) (d : Readouts) : Fin 8 → ℝ :=
  ![p.geo.sheet φ p.shock, p.geo.body φ p.drag, p.geo.body φ (p.visc false),
    p.geo.body φ (p.visc true), p.geo.sheet φ p.slip, d.space - p.growth φ,
    d.time - d.space, d.stopped - d.time]

def physical (i : Fin 8) := i.val < 5

theorem eight_balance (h : Solution p) (t : Test p.geo.zone φ) (b : FiniteHeat p φ)
    (d : Readouts) :
    ∑ i, p.eight φ d i = d.stopped + p.outflow φ - p.reversible φ := by
  simp [Flow.eight, Fin.sum_univ_succ]
  linarith only [five_heat h t b]

theorem physical_sign (h : Solution p) (hp : ∀ x, 0 ≤ φ x) (d : Readouts)
    (i : Fin 8) (hi : physical i) : 0 ≤ p.eight φ d i := by
  have a : 0 ≤ p.geo.sheet φ p.shock := by
    apply integral_nonneg_of_ae
    filter_upwards [h.transmission] with s hs
    exact mul_nonneg (sum_nonneg fun j _ => Face.Pair.shock_nonneg (hs j)) (hp _)
  have b : 0 ≤ p.geo.body φ p.drag := by
    refine sum_nonneg fun c _ => integral_nonneg_of_ae ?_
    filter_upwards [h.interior c] with x hx
    exact mul_nonneg (dragAt_nonneg hx.dissipate) (hp x)
  have v (l : Bool) : 0 ≤ p.geo.body φ (p.visc l) := by
    refine sum_nonneg fun c _ => integral_nonneg_of_ae ?_
    filter_upwards [h.interior c] with x hx
    exact mul_nonneg (loss_nonneg hx.viscosity (p.solid c) l) (hp x)
  have w : 0 ≤ p.geo.sheet φ p.slip := by
    apply integral_nonneg_of_ae
    filter_upwards [h.transmission] with s hs
    exact mul_nonneg (sum_nonneg fun j _ => Face.Pair.slip_nonneg (hs j)) (hp _)
  fin_cases i <;> simp +decide [physical, Flow.eight] at hi ⊢
  · exact a
  · exact b
  · exact v false
  · exact v true
  · exact w

end Kasumi.General
#print axioms Kasumi.General.split_action
#print axioms Kasumi.General.bulk_integrals
#print axioms Kasumi.General.surface_integrals
#print axioms Kasumi.General.five_heat
#print axioms Kasumi.General.eight_balance
#print axioms Kasumi.General.physical_sign
