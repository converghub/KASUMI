import ImpactStableArea

/-! In one observation the split has exactly one unseen degree of freedom, of strictly positive weight. -/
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

def heats (r : Rig) (f : Profile) (φ : Scalar) (q : ℝ) :=
  Flow.heats (mesh r f) (loads r f q) φ
def work (r : Rig) (f : Profile) (φ : Scalar) (q : ℝ) :=
  Flow.work (mesh r f) (loads r f q) φ
def cap (r : Rig) := ceiling (r.material true) r.o.d
abbrev Choice (r : Rig) (hp : 0 < (r.material true).p) :=
  Reconstruction (r.material true) hp r.o.rise

theorem cap_pos (r : Rig) : 0 < cap r := positive_ceiling _ r.o.rise

theorem exact_choice (hp : 0 < (r.material true).p) (q : ℝ) :
    (∃ w : Choice r hp, heat w = q) ↔ q ∈ Ioo 0 (cap r) := realize _ _ _ _

theorem fixed (r : Rig) (φ : Scalar) (q : ℝ) {i : Fin 5} (hi : i ≠ 0) :
    heats r f φ q i = Rail.heats r f φ i := by
  simp only [heats,Rail.heats,Flow.heats,slip_eq]
  generalize surface (mesh r f) (Flow.front (loads r f q)) φ = y
  generalize surface (mesh r f) (Flow.front (Rail.loads r f)) φ = z
  fin_cases i
  · exact False.elim (hi rfl)
  all_goals rfl

theorem shock_shift (h : Sees r φ) (q : ℝ) :
    heats r f φ q 0 = Rail.heats r f φ 0 + (q-reference r)*exposure r φ := by
  change surface (mesh r f) (Flow.front (loads r f q)) φ = _
  rw [shock_diff,surface_add (Rail.measurable _ _).front (regular_delta _ _) h.bounded h.compact,
    delta_eq]
  rfl

theorem work_shift (h : Sees r φ) (q : ℝ) :
    work r f φ q = Rail.work r f φ - (q-reference r)*exposure r φ := by
  rw [work,Rail.work,Flow.work,Flow.work,work_diff,
    surface_add (Rail.measurable _ _).pressure (regular_delta _ _) h.bounded h.compact,
    delta_eq]
  ring

theorem all_positive (h : Sees r φ) (i : Fin 5) :
    0 < heats r f φ (heat v) i := by
  by_cases he : i = 0
  · subst i
    have hv : heat v ∈ Ioo 0 (cap r) := heat_mem v
    obtain ⟨w,hw⟩ := (exact_choice hp (heat v/2)).mpr
      ⟨half_pos hv.1,(half_lt_self hv.1).trans hv.2⟩
    have hc : 0 ≤ heats r f φ (heat w) 0 :=
      Flow.five_nonneg (solved w f (Subset.refl _)) h.physical h.nonneg 0
    rw [hw,shock_shift f h] at hc
    rw [shock_shift f h]
    linarith only [hc,mul_pos hv.1 (strictly_seen h)]
  rw [fixed f _ _ _ he]
  exact Rail.positive h i

theorem coupled (h : Sees r φ) (ht : Test φ) :
    Flow.Distribution (mesh r f) (loads r f (heat v)) (domain r.d) ∧
    reading r f φ - work r f φ (heat v) = ∑ i, heats r f φ (heat v) i ∧
    (∀ i, 0 < heats r f φ (heat v) i) :=
  ⟨distribution v f (Subset.refl _),
    Flow.five (smooth r f) (solved v f (Subset.refl _)) (measurable f _ _) ht h.physical,
    all_positive v f h⟩

end Kasumi.Impact.Atlas.Rail.Stability
#print axioms Kasumi.Impact.Atlas.Rail.Stability.cap_pos
#print axioms Kasumi.Impact.Atlas.Rail.Stability.exact_choice
#print axioms Kasumi.Impact.Atlas.Rail.Stability.fixed
#print axioms Kasumi.Impact.Atlas.Rail.Stability.shock_shift
#print axioms Kasumi.Impact.Atlas.Rail.Stability.work_shift
#print axioms Kasumi.Impact.Atlas.Rail.Stability.all_positive
#print axioms Kasumi.Impact.Atlas.Rail.Stability.coupled
