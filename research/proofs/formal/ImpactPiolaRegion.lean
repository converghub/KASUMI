import ImpactPiolaSource

/-! Intrinsic integrals use the open material side of the interface
and the unmodified density, deformation and velocity of Solution.field.
The spatial summation is over exactly three Eulerian coordinates. -/
noncomputable section
namespace Kasumi.Impact.Piola
open Coupled Wedge Film MeasureTheory

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool)

def solidRegion := w.box ∩ {z | S.material z = .solid}

theorem region_iff (z : X) :
    z ∈ solidRegion w ↔ z ∈ w.box ∧ Solution.wall S (z 0) < z 1 := by
  simp only [solidRegion,Set.mem_inter_iff,Set.mem_setOf_eq,Solution.right_solid]

def columnWork (A : Axis) (ψ : Scalar) : Scalar := fun z =>
  let B := Solution.field d w b i z
  ∑ k : Axis, B.ρ z * B.F z k A * dx k.succ ψ z

def evolutionWork (j A : Axis) (ψ : Scalar) : Scalar := fun z =>
  let B := Solution.field d w b i z
  B.ρ z * B.F z j A * dx 0 ψ z +
    ∑ k : Axis, (B.ρ z * B.v z k * B.F z j A - B.ρ z * B.F z k A * B.v z j) * dx k.succ ψ z

variable {ψ : Scalar}

theorem column_pairing (A : Axis) (ψ : Scalar) (z : X) :
    work ψ (column (Solution.field d w b i z) A) z = columnWork d w b i A ψ z := by
  rw [work,Fin.sum_univ_succ,column_time,zero_mul,zero_add]
  rfl

theorem evolution_pairing (j A : Axis) (ψ : Scalar) (z : X) :
    work ψ (evolution (Solution.field d w b i z) j A) z = evolutionWork d w b i j A ψ z := by
  rw [work,Fin.sum_univ_succ,evolution_time]
  rfl

theorem restrict_work (P : Body → Current) (f : Scalar) {V : ℝ}
    (he : ∀ z, work ψ (P (Solution.field d w b i z)) z = f z)
    (hw : Weak w ψ (zeroExtend d w b i P) V) :
    IntegrableOn f (solidRegion w) volume ∧ (∫ z in solidRegion w, f z) = V := by
  have hm := Second.material_measurable S .solid
  have eq : work ψ (zeroExtend d w b i P) = {z | S.material z = .solid}.indicator f := by
    funext z
    rw [Set.indicator_apply,←he z]
    by_cases hs : S.material z = .solid <;> simp [work,zeroExtend,hs]
  have hi := hw.integrable
  have hv : (∫ z in w.box, work ψ (zeroExtend d w b i P) z) = V := hw.identity
  rw [eq,setIntegral_indicator hm] at hv
  rw [eq,IntegrableOn,integrable_indicator_iff hm,IntegrableOn,
    Measure.restrict_restrict hm,Set.inter_comm] at hi
  exact ⟨hi,hv⟩

variable (h : S.Oriented) (hp : ContDiff ℝ 1 ψ)
include h hp

theorem physical_column (A : Axis) :
    let C := column (plate d S.solid 0 b) A
    let E := column (plate d S.solid S.speed b) A
    IntegrableOn (columnWork d w b i A ψ) (solidRegion w) volume ∧
    (∫ z in solidRegion w, columnWork d w b i A ψ z) =
      (farTest w ψ - wallTest w ψ) * charge S A + transverse w C E ψ :=
  restrict_work d w b i (fun B => column B A) _ (column_pairing d w b i A ψ)
    (column_balance d w b i h hp A)

theorem physical_evolution (j A : Axis) :
    let C := evolution (plate d S.solid 0 b) j A
    let E := evolution (plate d S.solid S.speed b) j A
    IntegrableOn (evolutionWork d w b i j A ψ) (solidRegion w) volume ∧
    (∫ z in solidRegion w, evolutionWork d w b i j A ψ z) =
      timeEnds w C E ψ + (wallMotion d w b j ψ - farMotion d w b j ψ) * charge S A +
        transverse w C E ψ :=
  restrict_work d w b i (fun B => evolution B j A) _ (evolution_pairing d w b i j A ψ)
    (evolution_balance d w b i h hp j A)

theorem physical_interior (hs : w.Supported ψ) (hw : OffWall S ψ) (A : Axis) :
    (IntegrableOn (columnWork d w b i A ψ) (solidRegion w) volume ∧
      (∫ z in solidRegion w, columnWork d w b i A ψ z) = 0) ∧
    ∀ j, IntegrableOn (evolutionWork d w b i j A ψ) (solidRegion w) volume ∧
      (∫ z in solidRegion w, evolutionWork d w b i j A ψ z) = 0 := by
  obtain ⟨hc,he⟩ := intrinsic d w b i h hp hs hw A
  exact ⟨restrict_work d w b i (fun B => column B A) _ (column_pairing d w b i A ψ) hc,
    fun j => restrict_work d w b i (fun B => evolution B j A) _
      (evolution_pairing d w b i j A ψ) (he j)⟩

end Kasumi.Impact.Piola
#print axioms Kasumi.Impact.Piola.region_iff
#print axioms Kasumi.Impact.Piola.column_pairing
#print axioms Kasumi.Impact.Piola.evolution_pairing
#print axioms Kasumi.Impact.Piola.restrict_work
#print axioms Kasumi.Impact.Piola.physical_column
#print axioms Kasumi.Impact.Piola.physical_evolution
#print axioms Kasumi.Impact.Piola.physical_interior
