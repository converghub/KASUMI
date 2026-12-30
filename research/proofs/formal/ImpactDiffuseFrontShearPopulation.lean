import ImpactDiffuseFrontShearExperiment

/-!
The sheared and unsheared experiments have different velocity, total-energy and deformation
currents. They induce exactly the same projected mass measure and shock readings, with the
same unit tag.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (P : Waves) (φ : Scalar) (G : Plane → ℝ)

open Calorimetry
open Observation (hidden)

def erase (s : Sensor (experiment D P)) : Sensor (DiffuseFront.experiment D) :=
  ⟨s.φ,s.nice,s.finite,s.scope,s.pos⟩

def attach (s : Sensor (DiffuseFront.experiment D)) : Sensor (experiment D P) :=
  ⟨s.φ,s.nice,s.finite,s.scope,s.pos⟩

def sensor (a b : ℝ) : Sensor (experiment D P) := attach D P (DiffuseFront.sensor D a b)

theorem mass_same : recorded (experiment D P) φ = recorded (DiffuseFront.experiment D) φ := by
  have h (l r : Flow.Mesh Unit) (i : Unit) :
      carrierMass (sites D) (Curved.shock D.speed) l r φ i =
        fun y => |D.m| * φ (face (Curved.shock D.speed) y) := rfl
  simp only [recorded,experiment,DiffuseFront.experiment,mesh,DiffuseFront.mesh,population,
    zero_add,captured,corner,Fintype.sum_unique,h]

theorem heat_same : Calorimetry.shock (experiment D P) G φ =
    Calorimetry.shock (DiffuseFront.experiment D) G φ := by
  change surface (mesh D P) (Flow.front (loads (experiment D P) G)) φ =
    surface (DiffuseFront.mesh D) (Flow.front (loads (DiffuseFront.experiment D) G)) φ
  simp only [mesh,DiffuseFront.mesh,surface_split,surface_leaf,zero_add,
    Function.comp_def,Flow.front,loads,alter,experiment,DiffuseFront.experiment,sites,loading,
    point,meet]

theorem atomless : NoAtoms (recorded (experiment D P) φ) := by
  rw [mass_same]
  exact DiffuseFront.atomless D φ

theorem hidden_population :
    (recorded (experiment D P) φ).restrict (hidden positive (occupied D)) =
      recorded (experiment D P) φ := by
  rw [mass_same]
  exact DiffuseFront.hidden_population D φ

theorem mass_total (a b : ℝ) :
    recorded (experiment D P) (sensor D P a b).φ univ = ENNReal.ofReal (3*D.c*D.mach*(b-a)) := by
  rw [mass_same,← D.mass]
  exact DiffuseFront.weight D a b

theorem present {a b : ℝ} (h : a < b) : recorded (experiment D P) (sensor D P a b).φ ≠ 0 := by
  rw [mass_same]
  exact DiffuseFront.present D a b h

theorem automatically (hg : law (experiment D P) G) : observable (experiment D P) G := by
  refine ⟨hg,fun s => ?_⟩
  rw [mass_same]
  exact (DiffuseFront.automatically D hg).2 (erase D P s)

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.mass_same
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.heat_same
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.atomless
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.hidden_population
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.mass_total
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.present
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.automatically
