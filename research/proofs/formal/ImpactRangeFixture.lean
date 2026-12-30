import ImpactRangeFields

/-! Change the excitation, viscosity and elastic shear stiffness, with the remaining mechanical and caloric data held fixed. Profiles agree on neighborhoods of all observed heights. -/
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


structure Fixture (r : Rig) (c : Arc) (T a b : ℝ) : Prop where
  fixed : r.D = 0
  order : (r.material true).g.γ ≤ (r.material false).g.γ
  pressure : Rim.gap c < 1/r.p.γ
  time : 0 < T
  range : Band c a b

def stretch (r : Rig) := Rail.minStretch (r.material true)
def modulus (r : Rig) := (r.material true).P*(r.material true).ρ⁻¹

theorem modulus_pos (r : Rig) : 0 < modulus r :=
  mul_pos (r.material true).P_pos (inv_pos.mpr (r.material true).density)

theorem stretch_pos (r : Rig) : 0 < stretch r := (Rail.stretch_range _).1

theorem fixture_drive (hr : Fixture r c T a b) (d : Drive) : Fixture {r with d} c T a b :=
  ⟨hr.fixed,hr.order,hr.pressure,hr.time,hr.range⟩

theorem manufacture (hr : Fixture r c T a b)
    (hh : (report r f c 0 T a b).front = x 0)
    (hp : Produces (blockMass r a b) T r.d x)
    (ht : Safe T (stretch r) (modulus r) r.d) :
    Realized r f c T a b x := by
  have hs := (Rail.critical_slip_nonpos r).mpr hr.order
  have hv : T ≤ Rail.horizon r := horizon_iff.mpr ht
  refine ⟨hr.fixed,hr.range,hr.time,hv,
    fun v => flight_complete r f c v (hs.trans r.d.slip.le),
    fun v => (pressure_iff r f c v).mpr hr.pressure,
    mechanical f c hv,fun v => (channels f c v hr.fixed hr.time hr.range.ordered).mpr ⟨?_,hp⟩⟩
  rw [factorization f v c hr.fixed hr.time hr.range.ordered,
    ←factorization f 0 c hr.fixed hr.time hr.range.ordered]
  exact hh

theorem vary (hr : Fixture r c T a b) :
    (∃ g, Preserves S f g ∧ Realized {r with d} g c T a b x) ↔
    Allowed r c T a b S f (x 0) ∧ Produces (blockMass r a b) T d x ∧
      Safe T (stretch r) (modulus r) d := by
  have hi := front_image (S:=S) (f:=f) (c:=c) (r:={r with d}) (h:=x 0)
    0 hr.fixed hr.time hr.range.ordered
  constructor
  · rintro ⟨g,hg,he⟩
    have hy := (channels g c 0 he.fixed hr.time hr.range.ordered).mp (he.heat 0)
    exact ⟨hi.mp ⟨g,hg,hy.1⟩,hy.2,horizon_iff.mp he.valid⟩
  rintro ⟨ha,hb,hs⟩
  obtain ⟨g,hg,hh⟩ := hi.mpr ha
  exact ⟨g,hg,manufacture (fixture_drive hr d) hh hb hs⟩

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.modulus_pos
#print axioms Kasumi.Impact.Atlas.Realization.stretch_pos
#print axioms Kasumi.Impact.Atlas.Realization.fixture_drive
#print axioms Kasumi.Impact.Atlas.Realization.manufacture
#print axioms Kasumi.Impact.Atlas.Realization.vary
