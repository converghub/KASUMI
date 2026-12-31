import ImpactReinforcedHistory
import ImpactMoving

/-! Elastic substitution commutes with every Galilean translation.
Data equality compares the two materials in the same frame, with the
correct power of the transported loads. Currents need not be invariant
between different frames. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

variable {I : Type} (v : Vec) (S : Material) (p : Flow.Mesh I)

theorem boost_body (b : Body) :
    body S (Boost.body v b) = Boost.body v (body S b) := rfl

theorem boost_state (m : Flow.State I) :
    state S (Boost.state v m) = Boost.state v (state S m) := rfl

theorem boost_edge (e : Flow.Face I) :
    edge S (Boost.edge v e) = Boost.edge v (edge S e) := rfl

theorem boost_mesh : mesh S (Boost.mesh v p) = Boost.mesh v (mesh S p) := by
  induction p <;> simp only [mesh,Boost.mesh,boost_state, *]

theorem spatial : Boost.Spatial (mesh S p) ↔ Boost.Spatial p := by
  induction p <;> simp only [mesh,Boost.Spatial, *]

variable {S p} {J J' : Flow.Loads I} {A : Set X}

theorem boost_fits (h : Every (Fits S) p) : Every (Fits S) (Boost.mesh v p) :=
  Boost.every_mesh v h (fun _ hm i hs x => hm i hs (Boost.pull v x))

theorem boost_preserves (hj : Preserves S J J') :
    Preserves S (Boost.loads v J) (Boost.loads v J') := by
  intro e
  funext i
  rw [Boost.loads,Boost.loads,←boost_edge,hj]

variable [Fintype I]

theorem boost_measure (hp : Every (Fits S) p) (hj : Preserves S J J') :
    measure (Boost.mesh v (mesh S p)) (Boost.loads v J') =
      measure (Boost.mesh v p) (Boost.loads v J) := by
  rw [←boost_mesh]
  exact measure_eq (boost_fits v hp) (boost_preserves v hj)

open Control

theorem boost_experiment (hp : Every (Fits S) p) (hj : Preserves S J J')
    (hs : Boost.Spatial p) (hc : Flow.SmoothFlux p) (h : Flow.CoupledLaw p J A)
    (hm : Flow.MeasurableHeat p J) :
    let q := Boost.mesh v (mesh S p)
    let K := Boost.loads v J'
    let U := Boost.pull v ⁻¹' A
    Flow.SmoothFlux q ∧ Flow.CoupledLaw q K U ∧ Flow.Distribution q K U ∧
    Flow.MeasurableHeat q K ∧ measure q K = measure (Boost.mesh v p) (Boost.loads v J) ∧
    ∀ ws, Boost.SpatialWalls ws → ∀ a b, ledger q K (Boost.walls v ws) a b = ledger p J ws a b := by
  obtain ⟨_,h₀,h₁,h₂,h₃,_,hl,_⟩ := Boost.covariance v ((spatial S p).mpr hs)
    (smooth_mesh hp hc) (coupled hp hj h) (measurable hp hj hm)
  exact ⟨h₀,h₁,h₂,h₃,boost_measure v hp hj,fun ws hw a b =>
    (hl ws hw a b).trans (ledger_eq hp hj ws a b)⟩

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.boost_body
#print axioms Kasumi.Impact.Atlas.Reinforced.boost_state
#print axioms Kasumi.Impact.Atlas.Reinforced.boost_edge
#print axioms Kasumi.Impact.Atlas.Reinforced.boost_mesh
#print axioms Kasumi.Impact.Atlas.Reinforced.spatial
#print axioms Kasumi.Impact.Atlas.Reinforced.boost_fits
#print axioms Kasumi.Impact.Atlas.Reinforced.boost_preserves
#print axioms Kasumi.Impact.Atlas.Reinforced.boost_measure
#print axioms Kasumi.Impact.Atlas.Reinforced.boost_experiment
