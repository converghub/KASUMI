import medium_geometry

/-! Common boundaries of material labels and stability of a separated placement.
The enclosing ball is used only to control the change of displacement.
The reference set need not be convex or connected. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled Set Filter
open scoped RealInnerProductSpace Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (L : Kernel H) {K A B : Set Vec} {q : H}

theorem interface_image (hk : IsCompact K) (hi : InjOn (place L q) K)
    (ha : A ⊆ K) (hb : B ⊆ K) :
    closure (place L q '' A) ∩ closure (place L q '' B) =
      place L q '' (closure A ∩ closure B) := by
  have hf : Continuous (place L q) := continuous_id.add
    (continuous_pi fun i => (L.smooth i).continuous.inner continuous_const)
  have hc {S : Set Vec} (hs : S ⊆ K) :
      place L q '' closure S = closure (place L q '' S) :=
    image_closure_of_isCompact
      (hk.of_isClosed_subset isClosed_closure (closure_minimal hs hk.isClosed)) hf.continuousOn
  rw [← hc ha, ← hc hb]
  exact (hi.image_inter (closure_minimal ha hk.isClosed) (closure_minimal hb hk.isClosed)).symm

/-- Disjoint labels allow recovery of their common ambient boundary without
assuming that the placement is open on the outer boundary of the body. -/
theorem disjoint_front (hk : IsCompact K) (hi : InjOn (place L q) K)
    (ha : A ⊆ K) (hb : B ⊆ K) (hd : Disjoint A B) :
    frontier (place L q '' A) ∩ frontier (place L q '' B) =
      place L q '' (frontier A ∩ frontier B) := by
  have meet {S T : Set Vec} (he : Disjoint S T) :
      frontier S ∩ frontier T = closure S ∩ closure T := by
    rw [frontier_eq_closure_inter_closure,frontier_eq_closure_inter_closure]
    refine Subset.antisymm (fun _ hz => ⟨hz.1.1,hz.2.1⟩) ?_
    intro z hz
    exact ⟨⟨hz.1,closure_mono (fun _ ht => Set.disjoint_left.mp he.symm ht) hz.2⟩,
      ⟨hz.2,closure_mono (fun _ hs => Set.disjoint_left.mp he hs) hz.1⟩⟩
  rw [meet (hd.image hi ha hb),meet hd]
  exact interface_image L hk hi ha hb

theorem stable_separation {a : ℝ} (hk : IsCompact K) (ha : 0 < a)
    (h : ∀ x ∈ K, ∀ y ∈ K, a * ‖x-y‖ ≤ ‖place L q x - place L q y‖) :
    ∀ᶠ r in 𝓝 q, ∀ x ∈ K, ∀ y ∈ K,
      a / 2 * ‖x-y‖ ≤ ‖place L r x - place L r y‖ := by
  obtain ⟨R,hR⟩ := hk.isBounded.subset_closedBall 0
  obtain ⟨C,hC⟩ := bound_exists L (isCompact_closedBall (0 : Vec) R)
  have hn : ContinuousAt (fun r : H => 3 * C * ‖r-q‖) q := by fun_prop
  have hs : ∀ᶠ r in 𝓝 q, 3 * C * ‖r-q‖ < a / 2 :=
    hn.eventually_lt continuousAt_const (by simp [ha])
  filter_upwards [hs] with r hr
  intro x hx y hy
  let d := displ L (r-q)
  have hd : ∀ z ∈ Metric.closedBall (0 : Vec) R, DifferentiableAt ℝ d z :=
    fun z _ => differentiableAt_pi.mpr fun i =>
      ((L.smooth i).differentiable (by norm_num) z).inner ℝ (differentiableAt_const _)
  have hm := (convex_closedBall (0 : Vec) R).norm_image_sub_le_of_norm_fderiv_le
    hd (fun _ hz => hC.derivative (r-q) hz) (hR hy) (hR hx)
  have he : place L r x - place L r y - (d x - d y) = place L q x - place L q y := by
    funext i
    simp only [d,place,displ,Pi.add_apply,Pi.sub_apply,inner_sub_right]
    abel
  have ht := norm_sub_le (place L r x - place L r y) (d x - d y)
  rw [he] at ht
  linarith only [ht,h x hx y hy,hm,mul_le_mul_of_nonneg_right hr.le (norm_nonneg (x-y))]

theorem stable_injection {a : ℝ} (hk : IsCompact K) (ha : 0 < a)
    (h : ∀ x ∈ K, ∀ y ∈ K, a * ‖x-y‖ ≤ ‖place L q x - place L q y‖) :
    ∀ᶠ r in 𝓝 q, InjOn (place L r) K := by
  filter_upwards [stable_separation L hk ha h] with r hr
  intro x hx y hy he
  have ht := hr x hx y hy
  rw [he,sub_self,norm_zero] at ht
  by_contra hne
  exact (not_lt_of_ge ht)
    (mul_pos (half_pos ha) (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.interface_image
#print axioms Kasumi.FreeBoundary.Medium.disjoint_front
#print axioms Kasumi.FreeBoundary.Medium.stable_separation
#print axioms Kasumi.FreeBoundary.Medium.stable_injection
