import ImpactStableArcRead

/-! The sharp heat profile is unchanged by the extra liquid and curved interface. The pressure work need not agree. -/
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

def arcHeats (r : Rig) (f : Profile) (c : Rim.Arc) (φ : Scalar) (q : ℝ) :=
  Flow.heats (Rim.mesh r f c) (curved r f c q) φ

def arcWork (r : Rig) (f : Profile) (c : Rim.Arc) (φ : Scalar) (q : ℝ) :=
  Flow.work (Rim.mesh r f c) (curved r f c q) φ

theorem arc_other (r : Rig) (φ : Scalar) (q : ℝ) {i : Fin 5} (hi : i ≠ 0) :
    arcHeats r f c φ q i = Rim.heats r f c φ i := by
  simp only [arcHeats,Rim.heats,Flow.heats,curved_slip]
  generalize surface (Rim.mesh r f c) (Flow.front (curved r f c q)) φ = y
  generalize surface (Rim.mesh r f c) (Flow.front (Rim.loads r f c)) φ = z
  fin_cases i
  · exact False.elim (hi rfl)
  all_goals rfl

theorem arc_eq (h : Sees r φ) (q : ℝ) :
    arcHeats r f c φ q = heats r f φ q := by
  funext i
  by_cases hi : i = 0
  · subst i
    rw [shock_shift f h,←Rim.heats_eq r f c φ]
    change surface (Rim.mesh r f c) (Flow.front (curved r f c q)) φ = _
    rw [curved_shock,surface_add (Rim.measurable _ _ _).front (regular_delta _ _)
      h.bounded h.compact,curved_delta]
    rfl
  rw [arc_other f c _ _ _ hi,fixed f _ _ _ hi,Rim.heats_eq]

theorem arc_work_shift (h : Sees r φ) (q : ℝ) :
    arcWork r f c φ q = Rim.work r f c φ - (q-reference r)*exposure r φ := by
  rw [arcWork,Rim.work,Flow.work,Flow.work,curved_work,
    surface_add (Rim.measurable _ _ _).pressure (regular_delta _ _) h.bounded h.compact,
    curved_delta]
  ring

theorem arc_price (h : Sees r φ) (y ε : ℝ) :
    (∀ w : Models r, |arcHeats r f c φ (heat w) 0-y| ≤ ε) ↔
      |y-middle r f φ| + width r φ/2 ≤ ε := by
  simp only [arc_eq f c h,minimax f h]

end Kasumi.Impact.Atlas.Rail.Stability
#print axioms Kasumi.Impact.Atlas.Rail.Stability.arc_other
#print axioms Kasumi.Impact.Atlas.Rail.Stability.arc_eq
#print axioms Kasumi.Impact.Atlas.Rail.Stability.arc_work_shift
#print axioms Kasumi.Impact.Atlas.Rail.Stability.arc_price
