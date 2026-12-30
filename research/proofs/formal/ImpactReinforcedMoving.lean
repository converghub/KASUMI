import ImpactReinforcedSurface
import ImpactReinforcedPrecision

/-! In each frame the whole moving rig, including the fields, wall
fluxes and all eighteen residual certificates, carries exactly the same
data for every calibrated material. Stability is evaluated on the
translated physical points and the coefficient is frame independent. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Rail (Rig phase thermalEOS factor entropy)
open Interface.Germ (Agrees)
open Crossing (Profile)
open Control

variable (r : Rig) (f : Profile) (c : Rim.Arc) (v : Vec)

theorem spatial_rim : Boost.Spatial (Rim.mesh r f c) := by
  simp [Rim.mesh,Rim.stack,Rim.lower,Rail.top,Boost.Spatial,Curved.shock,Rail.plane,Rim.graph]
  exact ⟨show (2:Slot) ≠ 0 by decide,show (2:Slot) ≠ 0 by decide,show (2:Slot) ≠ 0 by decide⟩

def translated (S : Material) := Boost.mesh v (experiment r f c S)

def readingsIn (S : Material) :=
  measure (translated r f c v S) (Boost.loads v (Rim.loads r f c))

variable {r} {w : ℝ} {S : Material}

theorem same_frame (h : Twin r w S) :
    readingsIn r f c v S = measure (Boost.mesh v (Rim.mesh r f c)) (Boost.loads v (Rim.loads r f c)) :=
  boost_measure v (twin_rim h f c) (rim_loads r f c _)

theorem moving_law (h : Twin r w S) :
    let p := translated r f c v S
    let J := Boost.loads v (Rim.loads r f c)
    let U := Boost.pull v ⁻¹' Rim.domain r c
    Flow.SmoothFlux p ∧ Flow.CoupledLaw p J U ∧ Flow.Distribution p J U ∧
    Flow.MeasurableHeat p J ∧
    ∀ ws, Boost.SpatialWalls ws → ∀ a b, Rim.Sample r c ws a b →
      let m := ledger p J (Boost.walls v ws) a b
      Balance.Closed m ∧ 0 < m.front ∧ 0 < m.drag ∧ 0 < m.fluid ∧ 0 < m.solid ∧ 0 < m.slip := by
  obtain ⟨hc,hl,hd,hm,_,he⟩ := boost_experiment v (twin_rim h f c) (rim_loads r f c _)
    (spatial_rim r f c) (Rim.smooth _ _ _) (Rim.law _ _ _) (Rim.measurable _ _ _)
  refine ⟨hc,hl,hd,hm,fun ws hw a b hs => ?_⟩
  simp only [translated,experiment,he ws hw]
  exact (Rim.balance (f := f) hs).2.2

theorem moving_stable (h : Twin r w S) {x : X} (hx : Boost.pull v x ∈ Rim.domain r c)
    (i : Bool) (hi : ((select (translated r f c v S) x).phase i).solid = true) :
    let b := (select (translated r f c v S) x).phase i
    let y := Boost.pull v x
    let z := phase r true (sideIndex r y)
    let s := entropy z (factor i y)
    b.W = S.W ∧ b.P = S.P ∧ b.ρ x * jac (b.F x) = r.o.ρ ∧
    stiffness b x = 2*w*r.d.k ∧
    ∀ (hy : y 2 < 2) (u : Interface.Caloric),
      Agrees (thermalEOS z.g (Rail.factor_pos i y hy)) u (Interface.volume b x) s →
      Elliptic b x r.o.ρ u s (mixedMargin r) := by
  have hp : Boost.Spatial (experiment r f c S) := (spatial _ _).mpr (spatial_rim _ _ _)
  rw [translated,Boost.select_mesh v hp] at hi ⊢
  exact robust f c h (Boost.pull v x) hx i hi

theorem moving_films (h : Twin r w S) {β : Type} [Fintype β]
    (W : β → Surface.Layer (Flow.State Bool)) :
    Surface.Conserves (translated r f c v S) W (Boost.pull v ⁻¹' Rim.domain r c) ↔
      Surface.Conserves (Boost.mesh v (Rim.mesh r f c)) W (Boost.pull v ⁻¹' Rim.domain r c) :=
  boost_conserves_iff v (twin_rim h f c)

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.spatial_rim
#print axioms Kasumi.Impact.Atlas.Reinforced.same_frame
#print axioms Kasumi.Impact.Atlas.Reinforced.moving_law
#print axioms Kasumi.Impact.Atlas.Reinforced.moving_stable
#print axioms Kasumi.Impact.Atlas.Reinforced.moving_films
