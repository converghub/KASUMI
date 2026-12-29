import ImpactWindowMaterial

/-! Closure and strict positivity for arbitrary moving observation slabs, not just the full chamber. The ledger reads directly from the substituted mesh. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Window
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine Stability
open Crossing (Profile)
open Reinforced (Material Twin experiment twinBody mixedMargin)

variable {r : Rig} {k₀ : ℝ} {S : Material}
variable (f : Profile) (c : Rim.Arc)

variable (h : MaterialConditions r k₀ S)
include h

open Control
variable {a b : ℝ} {ws : List Wall}

def report (r : Rig) (f : Profile) (c : Rim.Arc) (S : Material)
    (ws : List Wall) (a b q : ℝ) :=
  Control.ledger (experiment r f c S) (curved r f c q) ws a b

theorem report_eq (ws : List Wall) (a b q : ℝ) :
    report r f c S ws a b q = arcBook r f c ws a b q :=
  Reinforced.ledger_eq (packet f c h) (preserves f c r S _) _ _ _

theorem balance (v : Models r) (s : Rim.Sample r c ws a b) :
    let m := experiment r f c S
    let J := curved r f c (Stability.heat v)
    let A := slab a b ws
    let l := report r f c S ws a b (Stability.heat v)
    Flow.Distribution m J (cell A) ∧
    (∀ i k, net m (Flow.flux i k) A (fun _ => 1) =
      account (Flow.source i k) (Flow.rhs J i k) m (Control.unit A)) ∧
    Balance.Closed l ∧ 0 < l.front ∧ 0 < l.drag ∧ 0 < l.fluid ∧ 0 < l.solid ∧ 0 < l.slip := by
  have hl := coupled f c h v s.inside
  dsimp only
  rw [report_eq f c h]
  exact ⟨distribution f c h v s.inside,phase_flux s.compact (smooth f c h) hl,
    (arc_balance v f c s).2.2⟩

theorem shift (s : Rim.Sample r c ws a b) (p q : ℝ) :
    report r f c S ws a b q =
      Stability.swap (report r f c S ws a b p) ((q-p)*exposure r (Control.unit (slab a b ws))) := by
  simp only [report_eq f c h,arc_move f c s p q]

theorem test_eq (φ : Scalar) (q : ℝ) :
    Flow.heats (experiment r f c S) (curved r f c q) φ = arcHeats r f c φ q :=
  congrFun (Reinforced.heats (packet f c h) (preserves f c r S q)) φ

theorem active (v : Models r) (φ : Scalar) (hs : Sees r φ) :
    let m := experiment r f c S
    let J := curved r f c (Stability.heat v)
    (∀ i, 0 < Flow.heats m J φ i) ∧ Flow.heats m J φ 0 =
      Stability.floor r f φ + Stability.heat v * exposure r φ ∧
    Flow.work m J φ = Rim.work r f c φ - (Stability.heat v - Stability.reference r) * exposure r φ := by
  dsimp only
  rw [test_eq f c h,arc_eq f c hs,Reinforced.experiment,
    Reinforced.work (packet f c h) (preserves f c r S _)]
  exact ⟨all_positive v f hs,affine f hs _,arc_work_shift f c hs _⟩

theorem five (v : Models r) {φ : Scalar} (hp : Test φ)
    (hs : Function.support φ ⊆ Rim.domain r c) :
    let m := experiment r f c S
    let J := curved r f c (Stability.heat v)
    Flow.observed m φ - Flow.work m J φ = ∑ i, Flow.heats m J φ i :=
  Flow.five (smooth f c h) (coupled f c h v (Subset.refl _))
    (measurable f c h _) hp hs

end Kasumi.Impact.Atlas.Rail.Window
#print axioms Kasumi.Impact.Atlas.Rail.Window.report_eq
#print axioms Kasumi.Impact.Atlas.Rail.Window.balance
#print axioms Kasumi.Impact.Atlas.Rail.Window.shift
#print axioms Kasumi.Impact.Atlas.Rail.Window.test_eq
#print axioms Kasumi.Impact.Atlas.Rail.Window.active
#print axioms Kasumi.Impact.Atlas.Rail.Window.five
