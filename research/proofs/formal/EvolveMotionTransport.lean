import EvolveMotionFlow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Compare transported fields at the same Eulerian point. Matching the
terminal positions before estimating the initial displacement avoids
applying two successive exponential stability factors. -/
noncomputable section
namespace Kasumi.EvolveMotion
open Set Metric
open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a b t δ ε η ρ : ℝ} {K K' L : ℝ≥0} {v w : ℝ → E → E}
  {x y : ℝ → E} {U V : ℝ × E → F}

/-- Backtrack equal terminal positions in two different velocity fields.
Only the first field needs a Lipschitz estimate for this comparison. -/
theorem footpoint_error (hv : Spatial v K a t)
    (hx : Track v a t x) (hy : Track w a t y) (hat : a ≤ t) (he : x t = y t)
    (hd : ∀ s ∈ Ioc a t, dist (w s (y s)) (v s (y s)) ≤ η) :
    dist (x a) (y a) ≤ gronwallBound 0 K η (t-a) := by
  have hm : MapsTo Neg.neg (Ico (-t) (-a)) (Ioc a t) :=
    fun _ hs => ⟨lt_neg.mp hs.2, neg_le.mp hs.1⟩
  have h : ∀ s ∈ Ico (-t) (-a), dist (reversed w s ((y ∘ Neg.neg) s))
      (reversed v s ((y ∘ Neg.neg) s)) ≤ η := by
    intro s hs
    simpa only [reversed, Function.comp_apply, dist_neg_neg] using hd (-s) (hm hs)
  have h0 : dist ((x ∘ Neg.neg) (-t)) ((y ∘ Neg.neg) (-t)) ≤ 0 := by simp [he]
  have h1 := error (spatial_reverse hv) (track_reverse hx)
    (change_velocity (exact_track (track_reverse hy)) h) h0
    (right_mem_Icc.mpr (neg_le_neg hat))
  simpa only [Function.comp_apply, neg_neg, neg_sub_neg, zero_add] using h1

/-- The directional derivative in space-time along (1,v). -/
def materialRate (v : ℝ → E → E) (U : ℝ × E → F) (a b s : ℝ) (p : E) : F :=
  fderivWithin ℝ U (Icc a b ×ˢ univ) (s,p) (1, v s p)

structure TransportResidual (v : ℝ → E → E) (U : ℝ × E → F) (a b ε : ℝ) : Prop where
  diff : DifferentiableOn ℝ U (Icc a b ×ˢ univ)
  bound : ∀ s ∈ Ico a b, ∀ p, ‖materialRate v U a b s p‖ ≤ ε

/-- Derive the variation along a characteristic from a field derivative,
including trajectories restricted to a shorter terminal time. -/
theorem along_track (hu : TransportResidual v U a b ε) (hx : Track v a t x)
    (ht : t ∈ Icc a b) : dist (U (t, x t)) (U (a, x a)) ≤ ε * (t-a) := by
  have hm : MapsTo (fun s => (s, x s)) (Icc a t) (Icc a b ×ˢ univ) :=
    fun _ hs => ⟨Icc_subset_Icc_right ht.2 hs, trivial⟩
  have h (s : ℝ) (hs : s ∈ Icc a t) :
      HasDerivWithinAt (fun r => U (r, x r)) (materialRate v U a b s (x s)) (Icc a t) s :=
    (hu.diff _ (hm hs)).hasFDerivWithinAt.comp_hasDerivWithinAt s
      ((hasDerivAt_id' s).hasDerivWithinAt.prodMk (hx s hs)) hm
  rw [dist_eq_norm]
  exact norm_image_sub_le_of_norm_deriv_le_segment' h
    (fun s hs => hu.bound s ⟨hs.1, hs.2.trans_le ht.2⟩ (x s)) t (right_mem_Icc.mpr ht.1)

theorem matched_transport (hv : Spatial v K a b)
    (hu : TransportResidual v U a b ε) (hw : TransportResidual w V a b ρ)
    (hl : LipschitzWith L (fun p => U (a,p)))
    (h0 : ∀ p, dist (U (a,p)) (V (a,p)) ≤ δ)
    (ht : t ∈ Icc a b) (hx : Track v a t x) (hy : Track w a t y) (he : x t = y t)
    (hd : ∀ s ∈ Ioc a t, dist (w s (y s)) (v s (y s)) ≤ η) :
    dist (U (t, x t)) (V (t, y t)) ≤
      δ + L * gronwallBound 0 K η (t-a) + (ε + ρ) * (t-a) := by
  have hv' : Spatial v K a t := fun s hs => hv s (Icc_subset_Icc_right ht.2 hs)
  have hp := footpoint_error hv' hx hy ht.1 he hd
  have hi : dist (U (a, x a)) (V (a, y a)) ≤ L * gronwallBound 0 K η (t-a) + δ :=
    (dist_triangle _ (U (a, y a)) _).trans (add_le_add
      ((hl.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hp L.coe_nonneg)) (h0 _))
  have h := (dist_triangle4_right (U (t, x t)) (V (t, y t)) (U (a, x a)) (V (a, y a))).trans
    (add_le_add (add_le_add (along_track hu hx ht) (along_track hw hy ht)) hi)
  linarith only [h]

/-- Uniform pointwise Eulerian error throughout the closed cylinder. -/
theorem eulerian_error [CompleteSpace E] (hv : Spatial v K a b) (htv : Temporal v a b)
    (hw : Spatial w K' a b) (htw : Temporal w a b)
    (hu : TransportResidual v U a b ε) (hf : TransportResidual w V a b ρ)
    (hl : LipschitzWith L (fun p => U (a,p)))
    (h0 : ∀ p, dist (U (a,p)) (V (a,p)) ≤ δ)
    (hd : ∀ s ∈ Ioc a b, ∀ p, dist (w s p) (v s p) ≤ η) :
    ∀ t ∈ Icc a b, ∀ p, dist (U (t,p)) (V (t,p)) ≤
      δ + L * gronwallBound 0 K η (t-a) + (ε + ρ) * (t-a) := by
  intro s hs p
  have sub := Icc_subset_Icc_right (a := a) hs.2
  have hu' : Spatial v K a s := fun r hr => hv r (sub hr)
  have hw' : Spatial w K' a s := fun r hr => hw r (sub hr)
  obtain ⟨x, hx, h⟩ := exists_terminal_track hs.1 hu' (fun q => (htv q).mono sub) p
  obtain ⟨y, hy, g⟩ := exists_terminal_track hs.1 hw' (fun q => (htw q).mono sub) p
  have he := matched_transport hv hu hf hl h0 hs h g (hx.trans hy.symm)
    (fun r hr => hd r ⟨hr.1, hr.2.trans hs.2⟩ (y r))
  rwa [hx, hy] at he

end Kasumi.EvolveMotion
#print axioms Kasumi.EvolveMotion.footpoint_error
#print axioms Kasumi.EvolveMotion.along_track
#print axioms Kasumi.EvolveMotion.matched_transport
#print axioms Kasumi.EvolveMotion.eulerian_error
