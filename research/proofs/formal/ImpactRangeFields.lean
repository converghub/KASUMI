import ImpactRangeViscosity

/-! A concrete PDE witness. It must work in all inertial frames, satisfy strong stability on the open time slab and close every shorter control experiment on every central subarc. A scalar balance assumption cannot replace the field laws. -/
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


def Mechanics (r : Rig) (f : Profile) (c : Arc) (T : ℝ) : Prop :=
  ∀ v t u z, t ∈ Ioc 0 T → Band c u z →
    Flow.Distribution (flight r f c v) (traction r f c v) (Control.cell (window r c v t u z)) ∧
    (∀ i k, Control.net (flight r f c v) (Flow.flux i k) (window r c v t u z) (fun _ => 1) =
      account (Flow.source i k) (Flow.rhs (traction r f c v) i k) (flight r f c v)
        (Control.unit (window r c v t u z))) ∧
    Balance.Closed (report r f c v t u z) ∧
    flux r f c v t u z .mass = 0 ∧
    (∀ k, flux r f c v t u z (.impulse k) = 2 * bandWork c (Surface.step k) t u z) ∧
    flux r f c v t u z .energy = 2 * bandWork c v t u z

structure Realized (r : Rig) (f : Profile) (c : Arc) (T a b : ℝ) (x : Channels) : Prop where
  fixed : r.D = 0
  range : Band c a b
  time : 0 < T
  valid : T ≤ Rail.horizon r
  motion : ∀ v, Motion r f c v
  pressure : ∀ v, positivePressure (flight r f c v)
  mechanical : Mechanics r f c T
  heat : ∀ v, physicalChannels (report r f c v T a b) = x

theorem mechanical (f : Profile) (c : Arc) (ht : T ≤ Rail.horizon r) : Mechanics r f c T := by
  intro w t u z hh hb
  have hs : t ≤ r.d.ν/r.d.k := hh.2.trans (ht.trans (min_le_left _ _))
  obtain ⟨hd,he,hc,_⟩ := band_balance (r:=r) f w hb hh.1 hs
  exact ⟨hd,he,hc,net_transfer f w hb hh.1 hs⟩

theorem channels (f : Profile) (c : Arc) (v : Vec) (hD : r.D = 0) (hT : 0 < T)
    (hab : a < b) :
    physicalChannels (report r f c v T a b) = x ↔
    (report r f c v T a b).front = x 0 ∧ Produces (blockMass r a b) T r.d x := by
  obtain ⟨hd,hf,hs,hl⟩ := chamber_laws f c v hD hab hT
  constructor
  · rintro rfl
    exact ⟨rfl,hd,hf,hs,hl⟩
  rintro ⟨hh,h⟩
  funext i
  fin_cases i
  · exact hh
  · exact hd.trans h.1.symm
  · exact hf.trans h.2.1.symm
  · exact hs.trans h.2.2.1.symm
  exact hl.trans h.2.2.2.symm

theorem admissible (h : Realized r f c T a b x) : Admissible x := by
  have hd := h.valid.trans (min_le_left _ _)
  have hp := (band_balance f 0 h.range h.time hd).2.2.2.1
  have he := (channels f c 0 h.fixed h.time h.range.ordered).mp (h.heat 0)
  exact ⟨hp.trans_eq he.1,signs (block_positive r h.range.ordered)
    h.time he.2 ((horizon_iff.mp h.valid).1)⟩

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.mechanical
#print axioms Kasumi.Impact.Atlas.Realization.channels
#print axioms Kasumi.Impact.Atlas.Realization.admissible
