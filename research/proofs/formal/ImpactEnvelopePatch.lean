import ImpactEnvelopeMix
import ImpactEnvelopeCap

/-! Keep an arbitrary local germ while controlling the slope far from it. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {K : Set (Dual E)} {f g : E → ℝ} {p : E}


variable {a R δ : ℝ}

def patch (f : E → ℝ) (p : E) (a R : ℝ) (x : E) :=
  if dist x p ≤ R then mix (a*R/8) f (cap f p a R) x else cap f p a R x

omit [InnerProductSpace ℝ E] in
theorem mix_left (hδ : 0 < δ) (hf : ContinuousAt f p) (hg : ContinuousAt g p)
    (h : g p + δ < f p) : mix δ f g =ᶠ[𝓝 p] f := by
  filter_upwards [((hg.add continuousAt_const).eventually_lt hf h)] with x hx
  exact join_left hδ hx.le

omit [InnerProductSpace ℝ E] in
theorem mix_right (hδ : 0 < δ) (hf : ContinuousAt f p) (hg : ContinuousAt g p)
    (h : f p + δ < g p) : mix δ f g =ᶠ[𝓝 p] g := by
  filter_upwards [((hf.add continuousAt_const).eventually_lt hg h)] with x hx
  exact join_right hδ hx.le

theorem patch_near (ha : 0 < a) (hR : 0 < R) (hf : ContinuousAt f p) :
    patch f p a R =ᶠ[𝓝 p] f := by
  have h : cap f p a R p + a*R/8 < f p := by
    rw [cap_center f p a hR]
    linarith [mul_pos ha hR]
  filter_upwards [Metric.ball_mem_nhds p hR,
    mix_left (by positivity : 0 < a*R/8) hf
      (cap_smooth f p a hR).continuous.continuousAt h] with x hx he
  exact (if_pos (Metric.mem_ball.mp hx).le).trans he

theorem cap_away (ha : 0 < a) (hR : 0 < R) {x : E} :
    cap f p a R x ≤ tangent f p x + a * dist x p := by
  have h := (radius_bounds (r := R/4) p x).2
  rw [abs_of_pos (by positivity)] at h
  unfold cap
  rw [dist_eq_norm]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ ha.le
  linarith

theorem patch_seam (ha : 0 < a) (hR : 0 < R) {x : E} (hd : dist x p = R)
    (hf : ContinuousAt f x) (hb : f x - tangent f p x ≤ (a/8)*dist x p) :
    patch f p a R =ᶠ[𝓝 x] cap f p a R := by
  have h : f x + a*R/8 < cap f p a R x := by
    have l := (radius_bounds (r := R/4) p x).1
    rw [← dist_eq_norm, hd] at l
    rw [hd] at hb
    unfold cap
    linarith [mul_pos ha hR, mul_le_mul_of_nonneg_left l ha.le]
  filter_upwards [mix_right (by positivity : 0 < a*R/8) hf
    (cap_smooth f p a hR).continuous.continuousAt h] with y hy
  unfold patch
  split_ifs
  · exact hy
  · rfl

theorem patch_good (hc : Convex ℝ K) (ha : 0 < a) (hR : 0 < R)
    (hk : Metric.closedBall (fderiv ℝ f p) a ⊆ K)
    (h : ∀ x, dist x p ≤ R → GoodAt K f x ∧ f x - tangent f p x ≤ (a/8)*dist x p) :
    Good K (patch f p a R) := by
  intro x
  have H := cap_good ha hR hk x
  rcases lt_trichotomy (dist x p) R with hl | he | hg
  · apply local_congr (mix_good hc (by positivity : 0 < a*R/8) (h x hl.le).1 H)
    filter_upwards [((continuous_id.dist continuous_const).continuousAt.eventually
      (gt_mem_nhds hl))] with y hy
    exact if_pos (le_of_lt hy)
  · exact local_congr H (patch_seam ha hR he (h x he.le).1.smooth.continuousAt (h x he.le).2)
  · apply local_congr H
    filter_upwards [((continuous_id.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds hg))] with y hy
    exact if_neg (not_le.mpr hy)

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.mix_left
#print axioms Kasumi.Impact.Envelope.mix_right
#print axioms Kasumi.Impact.Envelope.patch_near
#print axioms Kasumi.Impact.Envelope.cap_away
#print axioms Kasumi.Impact.Envelope.patch_seam
#print axioms Kasumi.Impact.Envelope.patch_good
