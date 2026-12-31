import ImpactCylinderRimBox
import ImpactCylinderRimEntropy

/-! Moving control chambers have the same thermal ledger as their base
chambers. In particular the heat channels and entropy outflows are strict. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

open Control

variable {r c} {a b T : ℝ}

theorem band_compact : IsCompact (closure (cell (window r c v T a b))) :=
  Boost.moved_compact v band_spatial (box_bounded _ _ _ _ _)

theorem band_law (h : Band c a b) (hT : 0 < T) (ht : T ≤ r.d.ν / r.d.k) :
    Flow.CoupledLaw (flight r f c v) (traction r f c v) (cell (window r c v T a b)) := by
  rw [window_frame]
  exact Boost.coupled v (spatial r f c) (Rim.restricted _ _ _ (band_sample h hT ht).inside)

theorem entropy_sum (hT : 0 < T) (r : Rig) (c : Arc) (a b : ℝ) :
    net (flight r f c v) (heatCurrent r c v i) (window r c v T a b) (fun _ => 1) =
    net (Rim.mesh r f c) (Rim.entropyCurrent r c i) (slab 0 T (sides r c T a b)) (fun _ => 1) := by
  rw [window,flight,faces_of_slab _ _ hT,faces_of_slab _ _ hT,
    Boost.slice_mesh v (spatial r f c) (heat_current_frame r c v i)
      (show (upper 0 T).g = Control.plane 0 T from rfl) band_spatial,
    Boost.slice_mesh v (spatial r f c) (heat_current_frame r c v i)
      (show (lower 0 0).g = Control.plane 0 0 from rfl) band_spatial,
    Boost.exterior_mesh v (spatial r f c) (heat_current_frame r c v i) band_spatial]

theorem entropy_outlet (h : Band c a b) (hT : 0 < T) (ht : T ≤ r.d.ν / r.d.k) :
    let ws := window r c v T a b
    let q := flight r f c v
    let C := heatCurrent r c v i
    net q C ws (fun _ => 1) =
      Flow.component q (Rim.volumeEntropy i) (Control.unit ws) +
        surface q (jump C) (Control.unit ws) := by
  dsimp only
  have hs := band_sample h hT ht
  rw [entropy_sum f v i hT,Rim.entropy_net _ _ _ _ _ hs.compact hs.inside]
  rw [window,flight,Boost.unit_slab v band_spatial,
    Boost.component_mesh v (spatial r f c) (volume_entropy_frame v i),
    Boost.surface_mesh v (spatial r f c)
      (fun _ he => Boost.jump_edge v (heat_current_frame r c v i) he)]

def report (r : Rig) (f : Profile) (c : Arc) (v : Vec) (T a b : ℝ) :=
  Control.ledger (flight r f c v) (traction r f c v) (Boost.walls v (sides r c T a b)) 0 T

theorem band_report :
    report r f c v T a b = Rim.ledger r f c (sides r c T a b) 0 T :=
  Boost.ledger_mesh _ (spatial _ _ _) band_spatial _ _ _

theorem band_balance (h : Band c a b) (hT : 0 < T) (ht : T ≤ r.d.ν / r.d.k) :
    let m := report r f c v T a b
    let ws := window r c v T a b
    let q := flight r f c v
    let J := traction r f c v
    Flow.Distribution q J (cell ws) ∧
    (∀ n k, net q (Flow.flux n k) ws (fun _ => 1) =
      account (Flow.source n k) (Flow.rhs J n k) q (Control.unit ws)) ∧
    Balance.Closed m ∧ 0 < m.front ∧ 0 < m.drag ∧ 0 < m.fluid ∧ 0 < m.solid ∧ 0 < m.slip := by
  have hh := band_law f v h hT ht
  have hc := smooth_flight r f c v
  refine ⟨Flow.distributional hc hh,phase_flux (band_compact v) hc hh,?_⟩
  rw [band_report]
  exact (Rim.balance (f := f) (band_sample h hT ht)).2.2

theorem entropy_in_band (h : Band c a b) (hT : 0 < T) (ht : T ≤ r.d.ν / r.d.k)
    (hs : Rail.criticalSlip r ≤ r.d.V) :
    0 < net (flight r f c v) (heatCurrent r c v i) (window r c v T a b) (fun _ => 1) := by
  rw [entropy_sum f v i hT]
  exact Rim.entropy_sample f i hs (band_sample h hT ht)

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.band_compact
#print axioms Kasumi.Impact.Atlas.Cylinder.band_law
#print axioms Kasumi.Impact.Atlas.Cylinder.entropy_sum
#print axioms Kasumi.Impact.Atlas.Cylinder.entropy_outlet
#print axioms Kasumi.Impact.Atlas.Cylinder.band_report
#print axioms Kasumi.Impact.Atlas.Cylinder.band_balance
#print axioms Kasumi.Impact.Atlas.Cylinder.entropy_in_band
