import ImpactPopulationBudget

/-! A baseline three-dimensional solution and its shared state coverage. The exposed cuts and the two traces of each active solid front carry the physical data. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Calorimetry
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope Kasumi.Impact.Envelope.Observation
open PhaseAffine Flow
open Rail.Stability (tagged encode smooth_encode)

variable {I : Type} [Fintype I]

structure Experiment (I : Type) [Fintype I] where
  p : Mesh I
  J : Loads I
  C : Face I → I → Site
  A : Set X
  S : Set Plane
  F : Plane → ℝ
  t : ℝ
  energy : ∀ x ∈ positive, TightAt t cone F x
  smooth : SmoothFlux p
  coupled : CoupledLaw p J A
  regular : MeasurableHeat p J
  physical : Labelled S (fun x hx => (energy x hx).1) J C p A
  trace : traceable C p

variable (E : Experiment I)

def law (G : Plane → ℝ) := CompatibleLaw E.t cone positive E.S E.F G

def loads (G : Plane → ℝ) := alter E.J E.C (G-E.F)

def recorded (φ : Scalar) := population E.C E.p φ

def shock (G : Plane → ℝ) (φ : Scalar) := heats E.p (loads E G) φ 0

structure Sensor (E : Experiment I) where
  φ : Scalar
  nice : Nice φ
  finite : HasCompactSupport φ
  scope : Function.support φ ⊆ E.A
  pos : 0 ≤ φ

variable {E} {G : Plane → ℝ}

theorem sensing (s : Sensor E) : Window s.φ :=
  ⟨s.nice,s.finite,s.pos⟩

def smoothSensor (φ : Scalar) (ht : Test φ) (hs : Function.support φ ⊆ E.A) (hp : 0 ≤ φ) :
    Sensor E := ⟨φ,nice ht.smooth.continuous,ht.cpt,hs,hp⟩

/-- Reconstructed from the internal energy current, also for discontinuous windows. -/
def physicalInput (p : Mesh I) (φ : Scalar) :=
  account (density current) (jump current) p φ

theorem finite_sensor (s : Sensor E) : IsFiniteMeasure (recorded E s.φ) :=
  population_finite E.trace (sensing s)

theorem base_loads (E : Experiment I) : loads E E.F = E.J := by
  funext e i
  simp only [loads,alter,debit,sub_self,indicator_zero',Pi.zero_apply,mul_zero,move,
    add_zero,sub_zero]

theorem governing (hg : law E G) :
    CoupledLaw E.p (loads E G) E.A ∧ Distribution E.p (loads E G) E.A ∧
    (∀ i q, rhs (loads E G) i q = rhs E.J i q) ∧
    Labelled E.S (fun x hx => (hg.stable x hx).1) (loads E G) E.C E.p E.A := by
  obtain ⟨hc,hd⟩ := weak_flow E.physical hg E.coupled E.smooth
  exact ⟨hc,hd,invariance _ _ _,relabel E.physical hg⟩

theorem base_law (E : Experiment I) : law E E.F :=
  ⟨E.energy,fun _ _ => .rfl⟩

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.sensing
#print axioms Kasumi.Impact.Atlas.Calorimetry.finite_sensor
#print axioms Kasumi.Impact.Atlas.Calorimetry.base_loads
#print axioms Kasumi.Impact.Atlas.Calorimetry.governing
#print axioms Kasumi.Impact.Atlas.Calorimetry.base_law
