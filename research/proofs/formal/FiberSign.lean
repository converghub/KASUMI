import FiberBoxes

namespace Kasumi.Fiber
open Cut Finset

open Set Filter Topology

def crossing (p : Pol) (I : Box ℚ) := decide (Q p I.1*Q p I.2 ≤ 0)

variable {p : Pol} {I : Box ℚ} {z : ℝ} {B : ℕ → Box ℚ}

theorem crosses : crossing p I = true ↔ E p I.1 * E p I.2 ≤ 0 := by
  rw [crossing,decide_eq_true_eq,←Q_cast,←Q_cast,←Rat.cast_mul,Rat.cast_nonpos]

theorem detected (hi : I.1 ≤ I.2) (hx : crossing p I=true) :
    ∃ x ∈ interval I, E p x=0 := by
  have h : (I.1:ℝ) ≤ I.2 := by exact_mod_cast hi
  rcases mul_nonpos_iff.mp (crosses.mp hx) with h₁ | h₂
  · exact intermediate_value_Icc' h (continuous_E p).continuousOn ⟨h₁.2,h₁.1⟩
  exact intermediate_value_Icc h (continuous_E p).continuousOn h₂

theorem simple_root (h : Focus B z) (he : E p z=0) (hd : E (slope p) z ≠ 0) :
    ∀ᶠ k in atTop, crossing p (B k)=true := by
  rcases lt_or_gt_of_ne hd with hn|hp
  · have hS : {x | E (slope p) x < 0} ∈ 𝓝 z :=
      (continuous_E (slope p)).continuousAt (gt_mem_nhds hn)
    filter_upwards [h.near hS] with k hk
    have hA : AntitoneOn (E p) (interval (B k)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc ..) (continuous_E p).continuousOn
      · exact fun x _ => (differentiates p x).differentiableAt.differentiableWithinAt
      intro x hx
      rw [(differentiates p x).deriv]
      exact (show E (slope p) x < 0 from hk (interior_subset hx)).le
    apply crosses.mpr
    have h₁ := hA (h.left k) (h.covers k) (h.covers k).1
    have h₂ := hA (h.covers k) (h.right k) (h.covers k).2
    rw [he] at h₁ h₂
    exact mul_nonpos_of_nonneg_of_nonpos h₁ h₂
  have hS : {x | 0 < E (slope p) x} ∈ 𝓝 z :=
    (continuous_E (slope p)).continuousAt (lt_mem_nhds hp)
  filter_upwards [h.near hS] with k hk
  have hA : MonotoneOn (E p) (interval (B k)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) (continuous_E p).continuousOn
    · exact fun x _ => (differentiates p x).differentiableAt.differentiableWithinAt
    intro x hx
    rw [(differentiates p x).deriv]
    exact (show 0 < E (slope p) x from hk (interior_subset hx)).le
  apply crosses.mpr
  have h₁ := hA (h.left k) (h.covers k) (h.covers k).1
  have h₂ := hA (h.covers k) (h.right k) (h.covers k).2
  rw [he] at h₁ h₂
  exact mul_nonpos_of_nonpos_of_nonneg h₁ h₂

end Kasumi.Fiber
#print axioms Kasumi.Fiber.crosses
#print axioms Kasumi.Fiber.detected
#print axioms Kasumi.Fiber.simple_root
