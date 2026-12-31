import GeneralOverlay

/-! Distributional transport of deformation, including internal traces.
Continuity of mass, momentum and energy alone does not impose these jumps. -/
noncomputable section
namespace Kasumi.General
open Coupled MeasureTheory

variable {C E I : Type*} [MeasurableSpace E] {p : Flow C E I} {φ : Scalar}

structure Compatible (p : Flow C E I) : Prop where
  columns : ∀ i a, p.geo.jump (p.current i (fun f => f.column a)) =ᵐ[p.geo.surface] (fun _ => 0)
  matrix : ∀ i j a, p.geo.jump (p.current i (fun f => f.evolution j a)) =ᵐ[p.geo.surface] (fun _ => 0)

theorem compatible_overlay (h : Compatible p) (a b M : ℝ) :
    Compatible (p.overlay a b M) := by
  constructor
  · rintro (i|i) k
    · exact h.columns i k
    · exact Filter.Eventually.of_forall fun _ => sub_self _
  · rintro (i|i) j k
    · exact h.matrix i j k
    · exact Filter.Eventually.of_forall fun _ => sub_self _

theorem silent_sheet {g : Geometry C E} {f : E → ℝ}
    (h : f =ᵐ[g.surface] (fun _ => 0)) : g.sheet φ f = 0 := by
  have e : (fun s => f s * φ (g.point s)) =ᵐ[g.surface] (fun _ => (0:ℝ)) := by
    filter_upwards [h] with s hs
    simp [hs]
  rw [Geometry.sheet, integral_congr_ae e, integral_zero]

variable [Fintype I] [Fintype C]

structure WeakSystem (p : Flow C E I) (φ : Scalar) : Prop where
  mass : ∀ i, p.geo.action φ (p.current i Bulk.Field.mass) = 0
  momentum : ∀ j, p.geo.action φ (p.sumCurrent (fun b => b.momentum j)) =
    -p.geo.sheet φ (fun s => ∑ i, (p.face s i).surfaceForce j)
  energy : p.geo.action φ (p.sumCurrent Bulk.Field.total) =
    -p.geo.sheet φ (fun s => ∑ i, (p.face s i).surfaceWork)
  piola : ∀ i a, p.geo.action φ (p.current i (fun f => f.column a)) = 0
  transport : ∀ i j a, p.geo.action φ (p.current i (fun f => f.evolution j a)) = 0
  heating : p.growth φ + p.outflow φ - p.reversible φ =
    p.geo.sheet φ p.shock + p.geo.body φ p.drag + p.geo.body φ (p.visc false) +
    p.geo.body φ (p.visc true) + p.geo.sheet φ p.slip

theorem weak_system (h : Solution p) (k : Compatible p) (t : Test p.geo.zone φ)
    (q : FiniteHeat p φ) : WeakSystem p φ :=
  ⟨mass_law h t, momentum_law h t, energy_law h t,
   fun i a => (piola_law h t i a).trans (silent_sheet (k.columns i a)),
   fun i j a => (deformation_law h t i j a).trans (silent_sheet (k.matrix i j a)),
   five_heat h t q⟩

end Kasumi.General
#print axioms Kasumi.General.compatible_overlay
#print axioms Kasumi.General.silent_sheet
#print axioms Kasumi.General.weak_system
