import ImpactRangeVisibility

/-! Prescribe an arbitrary laboratory Mach number, any supersonic incoming normal strength, two transverse velocities and signed incident vorticity. The same profile germs and boost can serve the whole family of thermal targets. -/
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

variable (p : Params) (G : StiffPhase.EOS) {d : Drive} {ξ : ℝ}


def anchor : ℝ := -1/2

structure Calibration (p : Params) (f : Profile) (v : Vec) (M ω : ℝ) : Prop where
  curl : deriv f.u anchor = -ω/p.M
  speed : (p.M*f.u anchor+v 0)^2 + (v 1)^2 + (v 2)^2 = M^2*(f.u anchor)^2

theorem calibrate (hM : 0 ≤ M) (y z ω : ℝ) (hs : M = 0 → y = 0 ∧ z = 0)
    (L : Finset ℝ) :
    ∃ (f : Profile) (v : Vec), Calibration p f v M ω ∧ v 1 = y ∧ v 2 = z ∧
      ∀ t ∈ L, f.u t = f.u anchor := by
  obtain ⟨u,w,hu,hy,hz,he⟩ := design p.M hM y z hs
  obtain ⟨g,hd,hg,_⟩ := arbitrary_speed L (-ω/p.M) hu one_pos
  have ha : g.u anchor = u := hg _ (Finset.mem_insert_self _ _)
  exact ⟨g,w,⟨hd,by rw [ha]; exact he⟩,hy,hz,
    fun t ht => (hg _ (Finset.mem_insert_of_mem ht)).trans ha.symm⟩

theorem still (hs : Preserves S f g) (ha : anchor ∈ S) (hc : Calibration p f v M ω) :
    Calibration p g v M ω := by
  have hi := hs anchor ha
  exact ⟨hi.deriv_eq.trans hc.curl,by rw [hi.eq_of_nhds]; exact hc.speed⟩

theorem law (hM : 0 ≤ M) (hc : Calibration r.p g v M ω) (hD : r.D = 0) (c : Arc)
    (i : Bool) (t z : ℝ) :
    readings r g c v i t z M r.p.M ω := by
  refine calibrated c i t z ω hM (a:=g.u anchor) rfl hc.curl ?_
  rw [hD,add_zero]
  exact hc.speed

theorem transverse_zero (hc : Calibration p f v M ω) (hM : M = 0) : v 1 = 0 ∧ v 2 = 0 := by
  have h := hc.speed
  rw [hM,zero_pow (by decide : 2 ≠ 0),zero_mul] at h
  constructor <;> nlinarith [sq_nonneg (p.M*f.u anchor+v 0),sq_nonneg (v 1),sq_nonneg (v 2)]

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.calibrate
#print axioms Kasumi.Impact.Atlas.Realization.still
#print axioms Kasumi.Impact.Atlas.Realization.law
#print axioms Kasumi.Impact.Atlas.Realization.transverse_zero
