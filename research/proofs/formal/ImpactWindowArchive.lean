import ImpactWindowReadings
import ImpactWindowRank

/-! Even knowing the whole elastic law, both thermal germs for every material label, and the records for every profile and cylinder does not reveal the mixed state. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Window
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine Stability
open Crossing (Profile)
open Reinforced (Material Twin experiment twinBody mixedMargin)

variable {r : Rig} {k₀ : ℝ} {S : Material}
variable (f : Profile) (c : Rim.Arc)

def observer (r : Rig) (j : Bool) (h : ℝ) :=
  𝓝 ((phase r true j).ρ⁻¹,entropy (phase r true j) h)

abbrev Calorimetry (r : Rig) := ∀ j : Bool, ∀ h : ℝ, 0 < h → Filter.Germ (observer r j h) ℝ

def usual (r : Rig) : Calorimetry r := fun j _ hh =>
  Filter.Germ.ofFun fun p => (thermalEOS (phase r true j).g hh).U p.1 p.2

def tested (v : Models r) : Calorimetry r := fun _ _ hh =>
  Filter.Germ.ofFun fun p => (lawFor v hh).U p.1 p.2

theorem calorimetry (v : Models r) : tested v = usual r := by
  funext j a ha
  exact Filter.Germ.coe_eq.mpr (at_phase v j ha)

structure Archive (r : Rig) where
  elasticity : Material
  calorimetry : Calorimetry r
  records : Profile → Rim.Arc → Reinforced.Record

def inspect (S : Material) (v : Models r) : Archive r where
  elasticity := S
  calorimetry := tested v
  records := fun g d => record r d (experiment r g d S) (curved r g d (Stability.heat v))

def common (r : Rig) (S : Material) : Archive r :=
  ⟨S,usual r,fun g d => observed g d r⟩

variable (h : MaterialConditions r k₀ S)
include h

theorem identical (v : Models r) : inspect S v = common r S := by
  simp only [inspect,common,calorimetry,measured _ _ h]

theorem insensitive {α : Type*} (A : Archive r → α) (v u : Models r) :
    A (inspect S v) = A (inspect S u) := by rw [identical h v,identical h u]

theorem same_response (v u : Models r) {x : X} (hx : x ∈ domain r.d) (hy : 1 ≤ x 2)
    (j i : Bool) (a b : Vec) (z : ℝ) :
    rankTest r S v j i x hx.2.2 a b z = rankTest r S u j i x hx.2.2 a b z ∧
      mixedMargin r * (dot a a * dot b b + z^2) ≤ rankTest r S v j i x hx.2.2 a b z :=
  ⟨same_second hx v u j i a b z,mixed h hx hy v j i a b z⟩

end Kasumi.Impact.Atlas.Rail.Window
#print axioms Kasumi.Impact.Atlas.Rail.Window.calorimetry
#print axioms Kasumi.Impact.Atlas.Rail.Window.identical
#print axioms Kasumi.Impact.Atlas.Rail.Window.insensitive
#print axioms Kasumi.Impact.Atlas.Rail.Window.same_response
