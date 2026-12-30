import ImpactRangeFixture

/-! Necessary and sufficient tests in a fixed mechanical stack. The unknown profile and shear drive are eliminated. Saturating the allowed horizon is permitted. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Realization
open Coupled MeasureTheory Set Filter
open scoped Topology

open Cylinder
open Crossing (Profile Params)
open Rail (Rig Drive)
open Rim (Arc)

variable {f g : Profile} {S : Set ℝ} {μ : Measure ℝ} {h : ℝ}

variable {r q : Rig} {c : Arc} {T a b M N ω ρ : ℝ} {v : Vec} {x : Channels}

variable {B J Q A : ℝ} {d : Drive}


def Feasible (r : Rig) (c : Arc) (T a b : ℝ) (S : Set ℝ) (f : Profile)
    (x : Channels) (R : Drive → Prop) :=
  ∃ d g, R d ∧ Preserves S f g ∧ Realized {r with d} g c T a b x

theorem factor (hr : Fixture r c T a b) (R : Drive → Prop) :
    Feasible r c T a b S f x R ↔
      Allowed r c T a b S f (x 0) ∧ ∃ d, Produces (blockMass r a b) T d x ∧
        Safe T (stretch r) (modulus r) d ∧ R d := by
  constructor
  · rintro ⟨d,g,hd,hg,he⟩
    obtain ⟨ha,hb,hs⟩ := (vary hr).mp ⟨g,hg,he⟩
    exact ⟨ha,d,hb,hs,hd⟩
  rintro ⟨ha,d,hb,hs,hd⟩
  obtain ⟨g,hg,he⟩ := (vary hr).mpr ⟨ha,hb,hs⟩
  exact ⟨d,g,hd,hg,he⟩

variable {ξ ν : ℝ} (he : ξ ∈ Ioo (0:ℝ) 1)
include he

theorem prescribed_shear (hr : Fixture r c T a b) :
    Feasible r c T a b S f x (fun d => d.ξ = ξ ∧ d.α = A) ↔
      Allowed r c T a b S f (x 0) ∧ Tail x ∧ 0 < A ∧
      Rate (blockMass r a b) T (stretch r) (modulus r) x A := by
  rw [factor hr,rate_image he (block_positive r hr.range.ordered) hr.time]

theorem prescribed_viscosity (hr : Fixture r c T a b) (hν : 0 < ν) :
    Feasible r c T a b S f x (fun d => d.ξ = ξ ∧ d.ν = ν) ↔
      Allowed r c T a b S f (x 0) ∧ Tail x ∧
      Budget (blockMass r a b) T (stretch r) (modulus r) ν x := by
  rw [factor hr,viscosity_image (block_positive r hr.range.ordered) hr.time (modulus_pos r) hν he]

theorem fixed_material (hr : Fixture r c T a b) :
    Feasible r c T a b S f x (fun d => d.ξ = ξ) ↔
      Allowed r c T a b S f (x 0) ∧ Tail x ∧
      demand x ≤ capacity (blockMass r a b) (stretch r) (modulus r) := by
  rw [factor hr,drive_image he (block_positive r hr.range.ordered) hr.time (stretch_pos r)]

theorem finite_samples (hr : Fixture r c T a b) (hs : S.Finite) :
    Feasible r c T a b S f x (fun d => d.ξ = ξ) ↔
      2*T*(b-a)*material r < x 0 ∧ Tail x ∧
      demand x ≤ capacity (blockMass r a b) (stretch r) (modulus r) := by
  rw [fixed_material he hr,blind (no_atoms c hs)]

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.factor
#print axioms Kasumi.Impact.Atlas.Realization.prescribed_shear
#print axioms Kasumi.Impact.Atlas.Realization.prescribed_viscosity
#print axioms Kasumi.Impact.Atlas.Realization.fixed_material
#print axioms Kasumi.Impact.Atlas.Realization.finite_samples
