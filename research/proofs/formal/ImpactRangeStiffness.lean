import ImpactRangeLoss

/-! The shear stiffness and the nominal viscosity are now both fixed across observations. Their ratio forces a straight line in the time-normalized dissipation data. -/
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

variable {ν k ξ L D : ℝ}


def Line (T ν k : ℝ) (x : Channels) := 2*ν*demand x = 7*k*T*x 2

theorem line (hh : Produces B T d x) : Line T d.ν d.k x := by
  rw [Line,demand_exact hh,hh.2.1]
  ring

theorem unique_spring (hh : Produces B T d x) (hl : Line T d.ν k x)
    (hT : 0 < T) (hf : 0 < x 2) : d.k = k := by
  have he := Eq.trans (line hh).symm hl
  apply mul_left_cancel₀ (show 7*T*x 2 ≠ 0 by positivity)
  linarith only [he]

theorem fixed_drive_image (hB : 0 < B) (hT : 0 < T) (hQ : 0 < Q)
    (hν : 0 < ν) (he : ξ ∈ Ioo (0:ℝ) 1) :
    (∃ d, Produces B T d x ∧ Safe T J Q d ∧ d.ξ = ξ ∧ d.ν = ν ∧ d.k = k) ↔
      Tail x ∧ Line T ν k x ∧ Budget B T J Q ν x := by
  constructor
  · rintro ⟨d,hh,hs,hξ,rfl,rfl⟩
    have hu := (viscosity_image hB hT hQ hν he).mp ⟨d,hh,hs,hξ,rfl⟩
    exact ⟨hu.1,line hh,hu.2⟩
  rintro ⟨hx,hl,hb⟩
  obtain ⟨d,hh,hs,hξ,hn⟩ := (viscosity_image hB hT hQ hν he).mpr ⟨hx,hb⟩
  rw [←hn] at hl
  exact ⟨d,hh,hs,hξ,hn,unique_spring hh hl hT hx.2.1⟩

theorem pinned (hr : Fixture r c T a b) (hν : 0 < ν) (he : ξ ∈ Ioo (0:ℝ) 1) :
    Feasible r c T a b S f x (fun d => d.ξ = ξ ∧ d.ν = ν ∧ d.k = k) ↔
      Allowed r c T a b S f (x 0) ∧ Tail x ∧ Line T ν k x ∧
        Budget (blockMass r a b) T (stretch r) (modulus r) ν x := by
  rw [factor hr,fixed_drive_image (block_positive r hr.range.ordered) hr.time (modulus_pos r) hν he]

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.line
#print axioms Kasumi.Impact.Atlas.Realization.unique_spring
#print axioms Kasumi.Impact.Atlas.Realization.fixed_drive_image
#print axioms Kasumi.Impact.Atlas.Realization.pinned
