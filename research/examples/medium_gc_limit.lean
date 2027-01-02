import medium_gc_law

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Global
open Coupled hiding elastic
open Set Metric EvolveMotion

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {S : System H} (P : Potential S) {q v : H} {T : ℝ} {y : ℝ → State H}

/-- On every compact interval where the original motion is regular,
small positive guard strengths preserve existence with linear state error. -/
theorem remove_guard (hT : 0 ≤ T) (hy : Weak S q v T y) :
    ∃ C > (0:ℝ), ∃ ρ > (0:ℝ), ∀ r : ℝ, 0 < r → r ≤ ρ →
      ∃ x, Motion P r q v T x ∧ ∀ t ∈ Icc 0 T, dist (x t) (y t) ≤ C*r := by
  have hp := weak_iff.mp hy
  have hc : ContinuousOn y (Icc 0 T) := fun t ht =>
    (hp.2 t ht).2.continuousAt.continuousWithinAt
  have hA := isCompact_Icc.image_of_continuousOn hc
  have ha : y '' Icc 0 T ⊆ valid S := image_subset_iff.mpr fun t ht => (hp.2 t ht).1
  obtain ⟨R,K,U,hR,hU,hf,hu⟩ := compact_lip hA (open_valid S) ha (field_lip S)
  obtain ⟨B,L,V,hB,_,hg,hv⟩ := compact_lip hA (open_valid S) ha (perturb_lip P)
  have hs : ∀ t ∈ Icc 0 T, closedBall (y t) (min R B) ⊆ U ∩ V :=
    fun t ht _ hz => ⟨hu _ (mem_image_of_mem y ht)
      (closedBall_subset_closedBall (min_le_left _ _) hz),
      hv _ (mem_image_of_mem y ht) (closedBall_subset_closedBall (min_le_right _ _) hz)⟩
  obtain ⟨M,hm⟩ := hA.exists_bound_of_continuousOn
    (show ContinuousOn (perturb P) (y '' Icc 0 T) from
      fun z hz => (perturb_lip P z (ha hz)).at_continuous.continuousWithinAt)
  let D := max 1 M
  have hD : 0 < D := lt_max_of_lt_left one_pos
  let C := max 1 (gronwallBound 0 (K+L) D T)
  have hC : 0 < C := lt_max_of_lt_left one_pos
  have hR' := lt_min hR hB
  refine ⟨C,hC,min 1 (min R B / C),lt_min one_pos (div_pos hR' hC),fun r hr hρ => ?_⟩
  obtain ⟨hr₁,hr₂⟩ := le_min_iff.mp hρ
  have hl : LipschitzOnWith (K+L) (flow P r) (U ∩ V) := by
    refine (hf.mono inter_subset_left).sub (LipschitzOnWith.of_dist_le_mul ?_)
    intro a ha b hb
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos hr]
    exact (mul_le_of_le_one_left dist_nonneg hr₁).trans (hg.dist_le_mul a ha.2 b hb.2)
  have he : Approx (fun _ => flow P r) 0 T y (fun t => field S (y t)) (r*D) := by
    refine ⟨hc,fun t ht => (hp.2 t (Ico_subset_Icc_self ht)).2.hasDerivWithinAt,fun t ht => ?_⟩
    rw [flow,dist_self_sub_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left
      ((hm _ (mem_image_of_mem y (Ico_subset_Icc_self ht))).trans (le_max_right _ _)) hr.le
  have hb : gronwallBound 0 (↑(K+L)) (r*D) T ≤ C*r := by
    rw [bound_scale,mul_comm C]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le
  have bd := tube_bound (le_refl (0:ℝ)) (mul_nonneg hr.le hD.le) hb
  obtain ⟨x,hx,hd⟩ := tube_path hT hR' hl he hs
    (x₀:=start q v) (δ:=0) (by rw [hp.1,dist_self])
    (fun t ht => (bd t ht).trans ((le_div_iff₀' hC).mp hr₂))
  exact ⟨x,motion_iff.mpr ⟨hx.1,fun t ht => ⟨hU (hx.2 t ht).1.1,(hx.2 t ht).2⟩⟩,
    fun t ht => (hd t ht).trans (bd t ht)⟩

/-- The unscaled potential stays bounded uniformly as its coefficient vanishes.
The neighborhood of the reference orbit need not be compact. -/
theorem bounded_value (hT : 0 ≤ T) (hy : Weak S q v T y) :
    ∃ M : ℝ, ∃ ρ > (0:ℝ), ∀ r : ℝ, 0 < r → r ≤ ρ →
      ∀ x, Motion P r q v T x → ∀ t ∈ Icc 0 T, P.value (x t).1 ≤ M := by
  have hp := weak_iff.mp hy
  have hc : ContinuousOn y (Icc 0 T) := fun t ht =>
    (hp.2 t ht).2.continuousAt.continuousWithinAt
  have hA := isCompact_Icc.image_of_continuousOn hc
  have hf : ∀ z ∈ y '' Icc 0 T, ContinuousAt (fun w : State H => P.value w.1) z := by
    rintro _ ⟨t,ht,rfl⟩
    exact (P.locally (q:=(y t).1) (hp.2 t ht).1).at_continuous.comp continuousAt_fst
  obtain ⟨M,hm⟩ := hA.exists_bound_of_continuousOn
    (show ContinuousOn (fun w : State H => P.value w.1) (y '' Icc 0 T) from
      fun z hz => (hf z hz).continuousWithinAt)
  have hu : y '' Icc 0 T ⊆ interior {z : State H | P.value z.1 < M+1} := by
    intro z hz
    apply mem_interior_iff_mem_nhds.mpr
    exact (hf z hz).eventually_lt continuousAt_const
      (lt_of_le_of_lt ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hm z hz))
        (lt_add_one M))
  obtain ⟨δ,hδ,hU⟩ := hA.exists_cthickening_subset_open isOpen_interior hu
  obtain ⟨C,hC,ρ,hρ,hl⟩ := remove_guard P hT hy
  refine ⟨M+1,min ρ (δ/C),lt_min hρ (div_pos hδ hC),fun r hr h x hx t ht => ?_⟩
  obtain ⟨hr₁,hr₂⟩ := le_min_iff.mp h
  obtain ⟨z,hz,hd⟩ := hl r hr hr₁
  rw [motion_unique hx hz ht]
  have hb : z t ∈ closedBall (y t) δ := (hd t ht).trans ((le_div_iff₀' hC).mp hr₂)
  have hu' := interior_subset (hU (closedBall_subset_cthickening (mem_image_of_mem y ht) δ hb))
  exact le_of_lt hu'

end Kasumi.FreeBoundary.Medium.Global
end
#print axioms Kasumi.FreeBoundary.Medium.Global.remove_guard
#print axioms Kasumi.FreeBoundary.Medium.Global.bounded_value
