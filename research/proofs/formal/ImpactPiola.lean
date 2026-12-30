import ImpactPiolaMotion
import ImpactPiolaJoined
import ImpactPiolaProbe
import ImpactPiolaPropagation

/-! Finite deformation of the solid in the coupled film. The laws use
the selected Eulerian state for every reflection regime. Only the
distortion and its velocity are needed, so no thermal start condition
is imposed. The boundary formulas for general tests are column_balance
and evolution_balance. The two-strip laws are joined_constraint and
joined_evolution. -/
noncomputable section
namespace Kasumi.Impact.Piola
open Coupled Wedge Film MeasureTheory

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool)

structure SolidLaw : Prop where
  system : ∀ z ∈ w.box, System (Solution.pair d w b z) z
  motion : ∀ᵐ z ∂volume.restrict (solidRegion w), Kinematics d w b i z ∧
    ∀ A, ClassicalLaw (solidColumn d w b i A) z ∧
      ∀ j, ClassicalLaw (solidEvolution d w b i j A) z
  wave : ∀ z A, Jump (plate d S.solid S.speed b) (plate d S.solid 0 b) axis S.solid.c z A
  interior : ∀ ψ, ContDiff ℝ 1 ψ → w.Supported ψ → OffWall S ψ → ∀ A,
    (IntegrableOn (columnWork d w b i A ψ) (solidRegion w) volume ∧
      (∫ z in solidRegion w, columnWork d w b i A ψ z) = 0) ∧
    ∀ j, IntegrableOn (evolutionWork d w b i j A ψ) (solidRegion w) volume ∧
      (∫ z in solidRegion w, evolutionWork d w b i j A ψ z) = 0
  extension : ∀ ψ, ContDiff ℝ 1 ψ → w.Supported ψ → ∀ A,
    Weak w ψ (solidColumn d w b i A) (-(wallTest w ψ * charge S A)) ∧
      ∀ j, Weak w ψ (solidEvolution d w b i j A) (wallMotion d w b j ψ * charge S A)
  constraint_criterion : ∀ A, (∀ ψ, ContDiff ℝ 1 ψ → w.Supported ψ →
    Weak w ψ (solidColumn d w b i A) 0) ↔ A ≠ 0
  evolution_criterion : ∀ j A, (∀ ψ, ContDiff ℝ 1 ψ → w.Supported ψ →
    Weak w ψ (solidEvolution d w b i j A) 0) ↔ A ≠ 0 ∨ j = 1

theorem solid_law (h : S.Oriented) : SolidLaw d w b i where
  system := fun z hz => (Solution.local_solution d w b i z h hz).1
  motion := actual_ae d w b i h
  wave := plate_jump d S.solid b h S.solid.speed
  interior := fun _ hp hs hw => physical_interior d w b i h hp hs hw
  extension := fun _ hp hs A => ⟨constraint_source d w b i h hp hs A,
    fun j => evolution_source d w b i h hp hs j A⟩
  constraint_criterion := column_zero_iff d w b i h
  evolution_criterion := evolution_zero_iff d w b i h

end Kasumi.Impact.Piola
#print axioms Kasumi.Impact.Piola.solid_law
