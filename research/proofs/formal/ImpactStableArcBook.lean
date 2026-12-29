import ImpactStableArcThermal

/-! Finite-volume ledger and its exact affine dependence inside the cylindrical chamber. -/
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

variable (c : Rim.Arc)
open Control

variable {a b : ℝ} {ws : List Wall}

def arcBook (r : Rig) (f : Profile) (c : Rim.Arc) (ws : List Wall) (a b q : ℝ) :=
  Control.ledger (Rim.mesh r f c) (curved r f c q) ws a b

theorem arc_shift (h : Rim.Sample r c ws a b) (q : ℝ) :
    arcBook r f c ws a b q =
      swap (Rim.ledger r f c ws a b) ((q-reference r)*exposure r (Control.unit (slab a b ws))) := by
  let φ := Control.unit (slab a b ws)
  change Balance.Ledger.mk _ _ _ (arcWork r f c φ q) (arcHeats r f c φ q 0)
    (arcHeats r f c φ q 1) (arcHeats r f c φ q 2)
    (arcHeats r f c φ q 3) (arcHeats r f c φ q 4) = _
  rw [arc_work_shift f c (Rim.sees h),arc_other f c _ _ _ (by decide : (1 : Fin 5) ≠ 0),
    arc_other f c _ _ _ (by decide : (2 : Fin 5) ≠ 0),
    arc_other f c _ _ _ (by decide : (3 : Fin 5) ≠ 0),
    arc_other f c _ _ _ (by decide : (4 : Fin 5) ≠ 0)]
  rw [arc_eq f c (Rim.sees h),shock_shift f (Rim.sees h),←Rim.heats_eq r f c _]
  rfl

theorem arc_move (h : Rim.Sample r c ws a b) (p q : ℝ) :
    arcBook r f c ws a b q =
      swap (arcBook r f c ws a b p) ((q-p)*exposure r (Control.unit (slab a b ws))) := by
  rw [arc_shift f c h,arc_shift f c h]
  simp only [swap]
  congr 1 <;> ring

theorem arc_closed (s : Rim.Sample r c ws a b) :
    Balance.Closed (arcBook r f c ws a b (heat v)) :=
  closed s.time s.compact (Rim.smooth r f c) (curved_solution v f c s.inside)
    (curved_measurable f c r _)

theorem arc_balance (s : Rim.Sample r c ws a b) :
    let A := slab a b ws
    let L := curved r f c (heat v)
    let m := arcBook r f c ws a b (heat v)
    Flow.Distribution (Rim.mesh r f c) L (cell A) ∧
    (∀ n k, net (Rim.mesh r f c) (Flow.flux n k) A (fun _ => 1) =
      account (Flow.source n k) (Flow.rhs (Rim.loads r f c) n k) (Rim.mesh r f c)
        (Control.unit A)) ∧
    Balance.Closed m ∧ 0 < m.front ∧ 0 < m.drag ∧ 0 < m.fluid ∧ 0 < m.solid ∧ 0 < m.slip := by
  intro A L m
  have h := all_positive v f (Rim.sees s)
  rw [←arc_eq f c (Rim.sees s)] at h
  exact ⟨Flow.distributional (Rim.smooth _ _ _) (curved_solution v f c s.inside),
    (Rim.balance (f := f) s).2.1,arc_closed v f c s,h 0,h 1,h 2,h 3,h 4⟩

end Kasumi.Impact.Atlas.Rail.Stability
#print axioms Kasumi.Impact.Atlas.Rail.Stability.arc_shift
#print axioms Kasumi.Impact.Atlas.Rail.Stability.arc_move
#print axioms Kasumi.Impact.Atlas.Rail.Stability.arc_closed
#print axioms Kasumi.Impact.Atlas.Rail.Stability.arc_balance
