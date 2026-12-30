import ImpactStableObserved
import ImpactRailMach

/-! An entire moving-volume ledger is fixed up to a single exchange between pressure work and shock heat. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Stability
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope

open PhaseAffine
open Crossing (Profile)
open Curved (shock)
variable {r : Rig} {hp : 0 < (r.material true).p}
variable (v : Reconstruction (r.material true) hp r.o.rise)
variable (f : Profile)

variable {φ : Scalar}

open Control

def book (r : Rig) (f : Profile) (ws : List Wall) (a b q : ℝ) :=
  Control.ledger (mesh r f) (loads r f q) ws a b

def swap (d : Balance.Ledger) (u : ℝ) : Balance.Ledger :=
  {d with work := d.work-u, front := d.front+u}

variable {a b : ℝ} {ws : List Wall}

theorem shift (s : Sample r ws a b) (q : ℝ) :
    book r f ws a b q =
      swap (Rail.ledger r f ws a b) ((q-reference r)*exposure r (Control.unit (slab a b ws))) := by
  let φ := Control.unit (slab a b ws)
  change Balance.Ledger.mk _ _ _ (work r f φ q) (heats r f φ q 0) (heats r f φ q 1)
    (heats r f φ q 2) (heats r f φ q 3) (heats r f φ q 4) = _
  rw [work_shift f (sees s),shock_shift f (sees s)]
  rw [fixed f _ _ _ (by decide : (1 : Fin 5) ≠ 0),
    fixed f _ _ _ (by decide : (2 : Fin 5) ≠ 0),
    fixed f _ _ _ (by decide : (3 : Fin 5) ≠ 0),
    fixed f _ _ _ (by decide : (4 : Fin 5) ≠ 0)]
  rfl

theorem move (s : Sample r ws a b) (p q : ℝ) :
    book r f ws a b q = swap (book r f ws a b p) ((q-p)*exposure r (Control.unit (slab a b ws))) := by
  rw [shift f s,shift f s]
  simp only [swap]
  congr 1 <;> ring

theorem closes (s : Sample r ws a b) :
    Balance.Closed (book r f ws a b (heat v)) :=
  closed s.time s.compact (smooth r f) (solved v f s.inside) (measurable f r _)

theorem all_channels (s : Sample r ws a b) :
    let A := slab a b ws
    let L := loads r f (heat v)
    let m := book r f ws a b (heat v)
    Flow.Distribution (mesh r f) L (cell A) ∧
    (∀ n k, net (mesh r f) (Flow.flux n k) A (fun _ => 1) =
      account (Flow.source n k) (Flow.rhs (Rail.loads r f) n k) (mesh r f)
        (Control.unit A)) ∧
    Balance.Closed m ∧ 0 < m.front ∧ 0 < m.drag ∧ 0 < m.fluid ∧ 0 < m.solid ∧ 0 < m.slip := by
  intro A L m
  have h := all_positive v f (sees s)
  exact ⟨distribution v f s.inside,(balance (f := f) s).2.1,closes v f s,
    h 0,h 1,h 2,h 3,h 4⟩

end Kasumi.Impact.Atlas.Rail.Stability
#print axioms Kasumi.Impact.Atlas.Rail.Stability.shift
#print axioms Kasumi.Impact.Atlas.Rail.Stability.move
#print axioms Kasumi.Impact.Atlas.Rail.Stability.closes
#print axioms Kasumi.Impact.Atlas.Rail.Stability.all_channels
