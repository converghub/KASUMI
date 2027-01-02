import medium_rv_continuum
import medium_rv_inverse

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound
open Set Filter
open scoped Topology NNReal


open Radial
variable {c κ : ℝ}

def Crossing (D τ t : ℝ) : Prop :=
  (0 < D ↔ t < τ) ∧ (D = 0 ↔ t = τ) ∧ (D < 0 ↔ τ < t)

theorem field_signs (hc : 0 < c) (hk : 0 < κ) (a : ℝ) (F : ℝ → ℝ) {t : ℝ}
    (ht : 0 < t) (Z : ℝ) :
    Crossing (excess c a κ t - released c κ F t Z) (1 + delay c) t := by
  have h := gap_signs hc (u := t-1) (by linarith)
  have hpos : 0 < 2*κ*c^2 := by positivity
  have hn : 2*κ*c^2*gap c (t-1) < 0 ↔ gap c (t-1) < 0 := by
    constructor
    · intro h'
      by_contra! h''
      exact not_lt_of_ge (mul_nonneg hpos.le h'') h'
    · exact fun h' => mul_neg_of_pos_of_neg hpos h'
  rw [Crossing,continuum_gap hc,mul_pos_iff_of_pos_left hpos,mul_eq_zero,
    or_iff_right hpos.ne',hn,h.1,h.2.1,h.2.2]
  exact ⟨by constructor <;> intro <;> linarith, by constructor <;> intro <;> linarith,
    by constructor <;> intro <;> linarith⟩

theorem compression (hc : 0 < c) :
    1 - Radial.scale c 0 / Radial.scale c (-1) = c / (1+c) := by
  have hi := scale_pos hc (-1)
  unfold Radial.scale at *
  field_simp

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.field_signs
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.compression
