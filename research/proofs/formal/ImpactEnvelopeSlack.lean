import ImpactEnvelopeLens
import ImpactEnvelopeHelly

/-! Concave signed clearance for the hidden energy and its two derivatives. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {p : Plane} {f F : Plane → ℝ} {S : Set Plane} {t u P T : ℝ}


def slack (t : ℝ) (p : Plane) (u : ℝ) (f : Plane → ℝ) (x : Plane) (r : Quote) :=
  min (u - (f x - pval f x*(p 0-x 0)+tval f x*(p 1-x 1) +
    penalty t r.1 r.2 (pval f x) (tval f x)))
    (f x - (u - r.1*(x 0-p 0)+r.2*(x 1-p 1) + penalty t r.1 r.2 (pval f x) (tval f x)))

theorem slack_pos (x : Plane) (r : Quote) :
    0 < slack t p u f x r ↔ Allows t p u r.1 r.2 f x := by
  rw [slack,lt_min_iff,sub_pos,sub_pos,Allows]

theorem slack_cont (x : Plane) : Continuous (slack t p u f x) := by
  unfold slack penalty
  fun_prop

theorem slack_data (hf : BoundedLaw t f) (r : Quote) :
    Continuous (fun x => slack t p u f x r) := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_iff_contDiffAt.mpr fun x => (hf x).1.smooth
  have hd : Continuous (fderiv ℝ f) := hc.continuous_fderiv (by simp)
  have hh := hc.continuous
  unfold slack penalty pval tval
  fun_prop

variable {a b : ℝ}

theorem penalty_convex (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1)
    (x y : Quote) (P T : ℝ) :
    penalty t (a*x.1+b*y.1) (a*x.2+b*y.2) P T ≤
      a*penalty t x.1 x.2 P T + b*penalty t y.1 y.2 P T := by
  rw [← sub_nonneg]
  convert (show 0 ≤ t/2*a*b*((x.1-y.1)^2+(x.2-y.2)^2) by positivity) using 1
  unfold penalty
  rw [show b = 1 - a by linarith]
  ring

theorem slack_mix (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1)
    (x : Plane) (r s : Quote) (v : ℝ) :
    a*slack t p u f x r + b*slack t p v f x s ≤
      slack t p (a*u+b*v) f x (a • r + b • s) := by
  have hz := penalty_convex ht ha hb hs r s (pval f x) (tval f x)
  simp only [slack,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  apply le_min
  · apply (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)).trans
    linear_combination hz - (f x - pval f x*(p 0-x 0)+tval f x*(p 1-x 1)) * hs
  · apply (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)).trans
    linear_combination hz + (f x) * hs

theorem slack_convex (ht : 0 ≤ t) (δ : ℝ) (x : Plane) :
    Convex ℝ {r | δ ≤ slack t p u f x r} := by
  intro r hr s hs a b ha hb hab
  have h := add_le_add (mul_le_mul_of_nonneg_left (mem_setOf.mp hr) ha)
    (mul_le_mul_of_nonneg_left (mem_setOf.mp hs) hb)
  rw [← add_mul,hab,one_mul] at h
  have H := h.trans (slack_mix ht ha hb hab x r s u)
  rw [← add_mul,hab,one_mul] at H
  exact H

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.slack_pos
#print axioms Kasumi.Impact.Envelope.slack_cont
#print axioms Kasumi.Impact.Envelope.slack_data
#print axioms Kasumi.Impact.Envelope.penalty_convex
#print axioms Kasumi.Impact.Envelope.slack_mix
#print axioms Kasumi.Impact.Envelope.slack_convex
