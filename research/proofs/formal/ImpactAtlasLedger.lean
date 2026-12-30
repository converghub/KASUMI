import ImpactAtlasBox
import CoupledBalance

/-! Every entry is a separate integral of the reconstructed fields, including both time traces. No equation is needed to price a failure of closure. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Control
open Coupled MeasureTheory Set Filter
open scoped Topology

open Flow
variable {I : Type} [Fintype I] {p : Mesh I} {J : Loads I}
  {a b : ℝ} {ws : List Wall}

def ledger (p : Mesh I) (J : Loads I) (ws : List Wall) (a b : ℝ) : Balance.Ledger :=
  let φ := unit (slab a b ws)
  let h := heats p J φ
  ⟨slice p current ws (lower 0 a),slice p current ws (upper 0 b),
    exterior p current ws a b,work p J φ,h 0,h 1,h 2,h 3,h 4⟩

def total (d : Balance.Ledger) := d.front+d.drag+d.fluid+d.solid+d.slip
def gap (d : Balance.Ledger) := d.last-d.first+d.exterior-d.work-total d

theorem total_eq :
    total (ledger p J ws a b) = ∑ i, heats p J (unit (slab a b ws)) i := by
  simp only [Fin.sum_univ_five,ledger,total]

theorem gap_bound (hab : a < b) (hk : IsCompact (closure (cell (slab a b ws))))
    (hc : SmoothFlux p) (hm : MeasurableHeat p J) :
    |gap (ledger p J ws a b)| ≤ budget p J (unit (slab a b ws)) := by
  have e := controls_net hk (smooth_heat hc) (volume_regular hm) (face_regular hm)
  rw [five_terms hm (unit_nice _) (unit_compact hk),faces_of_slab _ _ hab] at e
  rw [gap,total_eq]
  rw [←abs_neg]
  convert e using 2
  simp only [ledger]
  ring

theorem closed (hab : a < b) (hk : IsCompact (closure (cell (slab a b ws))))
    (hc : SmoothFlux p) (h : CoupledLaw p J (cell (slab a b ws)))
    (hm : MeasurableHeat p J) : Balance.Closed (ledger p J ws a b) := by
  obtain ⟨e,hp⟩ := five_flux hk hc h hm
  rw [faces_of_slab _ _ hab,←total_eq] at e
  exact ⟨e,hp 0,hp 1,hp 2,hp 3,hp 4⟩

end Kasumi.Impact.Atlas.Control
#print axioms Kasumi.Impact.Atlas.Control.total_eq
#print axioms Kasumi.Impact.Atlas.Control.gap_bound
#print axioms Kasumi.Impact.Atlas.Control.closed
