import ImpactCylinderRimSystem

/-! An arbitrary positive reference sound speed and an independent signed
upstream curl may be prescribed together. Absolute pressure is positive
throughout the moving mesh exactly below the stated pressure-gap limit. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

open Crossing (up down)

theorem arbitrary_speed (S : Finset ℝ) (ω : ℝ) {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε) :
    ∃ g : Profile, deriv g.u (-1/2) = ω ∧
      (∀ x ∈ insert (-1/2) S, g.u x = u) ∧ ∀ x, |g.u x - u| < ε := by
  obtain ⟨g,hd,hv,hs⟩ := Crossing.arbitrary_slope S (-1/2) (ω/u) (ε/u) (div_pos hε hu)
  refine ⟨⟨fun y => u * g.u y,contDiff_const.mul g.smooth,fun y => mul_pos hu (g.pos y)⟩,?_,
    fun x hx => ?_,fun x => ?_⟩
  · have he := ((g.smooth.differentiable (by norm_num) (-1/2)).hasDerivAt.const_mul u).deriv
    exact he.trans (by rw [hd,mul_div_cancel₀ _ hu.ne'])
  · exact (congrArg (u * ·) (hv x hx)).trans (mul_one _)
  change |u * g.u x - u| < _
  rw [← mul_sub_one,abs_mul,abs_of_pos hu]
  exact (lt_div_iff₀' hu).mp (hs x)

def positivePressure (q : Flow.Mesh Bool) :=
  Every (fun m => ∀ n x, 0 < (m.phase n).p x) q

theorem side_pressure :
    (up r.p).p ≤ (Rail.sideState r j).p := by
  cases j
  · exact le_rfl
  exact (Crossing.pressure_jump r.p).le

theorem pressure_iff :
    positivePressure (flight r f c v) ↔ Rim.gap c < 1/r.p.γ := by
  constructor
  · intro h
    change (Every _ _ ∧ Every _ _) at h
    exact sub_pos.mp (h.1.1.1 false 0)
  intro hc
  apply Boost.every_mesh v (P := fun m => ∀ n x, 0 < (m.phase n).p x)
    (p := Rim.mesh r f c)
  · have hs (j : Bool) : positivePressure (Rim.stack r f c j) := by
      have hp : 0 < (Rail.sideState r j).p := (Rail.sideState r j).pressure
      have he (b : Bool) : positivePressure (.leaf (Rail.layers r b j)) :=
        fun _ _ => hp.trans_eq (Rail.phase_pressure r b j).symm
      exact ⟨⟨fun _ _ => sub_pos.mpr (hc.trans_le (side_pressure r j)),fun _ _ => hp⟩,
        he false,he true⟩
    exact ⟨hs false,hs true⟩
  intro m hm n x
  exact hm n (Boost.pull v x)

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.arbitrary_speed
#print axioms Kasumi.Impact.Atlas.Cylinder.side_pressure
#print axioms Kasumi.Impact.Atlas.Cylinder.pressure_iff
