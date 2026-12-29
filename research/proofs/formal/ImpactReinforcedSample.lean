import ImpactReinforcedMaterial

/-! Every observation slab, including cells cut by contact lines and
the full open viscosity window, uses its actual loaded fluxes. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Crossing (Profile)
open Rail (Rig)
open Control

variable {r : Rig} {f : Profile} {c : Rim.Arc} {w : ℝ} {ws : List Wall} {a b : ℝ}

def window (r : Rig) := r.d.ν / r.d.k

theorem window_pos (r : Rig) : 0 < window r := div_pos r.d.viscosity r.d.stiffness

theorem rail_window :
    Rail.Sample r (Rail.chamber r (window r)) 0 (window r) :=
  Rail.sample (window_pos r) le_rfl

theorem rim_window :
    Rim.Sample r c (Rim.chamber r c (window r)) 0 (window r) :=
  Rim.sample (window_pos r) le_rfl

theorem rail_balance (h : Rail.Sample r ws a b) :
    let p := rail r f w
    let J := Rail.loads r f
    let m := ledger p J ws a b
    Flow.Distribution p J (cell (slab a b ws)) ∧
    (∀ n k, net p (Flow.flux n k) (slab a b ws) (fun _ => 1) =
      account (Flow.source n k) (Flow.rhs J n k) p (Control.unit (slab a b ws))) ∧
    m = Rail.ledger r f ws a b ∧
    Balance.Closed m ∧ 0 < m.front ∧ 0 < m.drag ∧ 0 < m.fluid ∧ 0 < m.solid ∧ 0 < m.slip := by
  intro p J m
  have h₁ := coupled (rail_fits r f w) (rail_loads r f _) (Rail.restricted h.inside)
  have he : m = Rail.ledger r f ws a b := ledger_eq (rail_fits r f w) (rail_loads r f _) ws a b
  rw [he]
  exact ⟨Flow.distributional (rail_smooth r f w) h₁,phase_flux h.compact (rail_smooth r f w) h₁,
    rfl,(Rail.balance (f := f) h).2.2⟩

theorem rim_balance (h : Rim.Sample r c ws a b) :
    let p := rim r f c w
    let J := Rim.loads r f c
    let m := ledger p J ws a b
    Flow.Distribution p J (cell (slab a b ws)) ∧
    (∀ n k, net p (Flow.flux n k) (slab a b ws) (fun _ => 1) =
      account (Flow.source n k) (Flow.rhs J n k) p (Control.unit (slab a b ws))) ∧
    m = Rim.ledger r f c ws a b ∧
    Balance.Closed m ∧ 0 < m.front ∧ 0 < m.drag ∧ 0 < m.fluid ∧ 0 < m.solid ∧ 0 < m.slip := by
  intro p J m
  have h₁ := coupled (rim_fits r f c w) (rim_loads r f c _) (Rim.restricted r f c h.inside)
  have he : m = Rim.ledger r f c ws a b :=
    ledger_eq (rim_fits r f c w) (rim_loads r f c _) ws a b
  rw [he]
  exact ⟨Flow.distributional (rim_smooth r f c w) h₁,
    phase_flux h.compact (rim_smooth r f c w) h₁,rfl,(Rim.balance (f := f) h).2.2⟩

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.window_pos
#print axioms Kasumi.Impact.Atlas.Reinforced.rail_window
#print axioms Kasumi.Impact.Atlas.Reinforced.rim_window
#print axioms Kasumi.Impact.Atlas.Reinforced.rail_balance
#print axioms Kasumi.Impact.Atlas.Reinforced.rim_balance
