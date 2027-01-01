import exchange

/-! Strict positivity and conservation along each material time fibre.
The Lipschitz estimate is local to a bounded set containing the candidate
trajectory and its projections to the faces of the positive orthant. -/
noncomputable section
namespace Kasumi.Continuum.Chamber
open Coupled General General.Thermal Exchange Evolve Set Metric
open scoped NNReal

def Inward (F : Law) :=
  ∀ x ∈ box, ∀ v : Vec, (∀ j, 0 ≤ v j) → ∀ i, v i = 0 → 0 ≤ F x v i

variable {F : Law} {u : Profile} {x : X}

theorem inward_decay (hf : ContDiff ℝ 1 (fun z : X × Vec => F z.1 z.2))
    (ha : Inward F) (R : ℝ) :
    ∃ K : ℝ≥0, ∀ z ∈ box, ∀ v : Vec, ‖(z,v)‖ ≤ R → (∀ j, 0 ≤ v j) →
      ∀ i, 0 ≤ (K : ℝ) * v i + F z v i := by
  let A := closedBall (0 : X × Vec) R
  obtain ⟨L,hL⟩ := (isCompact_closedBall (0 : X × Vec) R).exists_bound_of_continuousOn
    (hf.continuous_fderiv le_rfl).continuousOn
  have hl : LipschitzOnWith L.toNNReal (fun z : X × Vec => F z.1 z.2) A :=
    (convex_closedBall _ _).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun y _ => hf.differentiable le_rfl y)
      (fun y hy => NNReal.coe_le_coe.mp ((hL y hy).trans (Real.le_coe_toNNReal L)))
  refine ⟨L.toNNReal,fun z hz v hv hn i => ?_⟩
  let w : Vec := Function.update v i 0
  have hw : ∀ j, 0 ≤ w j := by
    intro j
    by_cases e : j = i
    · simp [e,w]
    · simpa [e,w] using hn j
  have ha' := ha z hz w hw i (by simp [w])
  have hwv : ‖w‖ ≤ ‖v‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
    intro j
    by_cases e : j = i
    · simp [e,w]
    · simpa [e,w] using norm_le_pi_norm v j
  have hm : (z,w) ∈ A := by
    apply mem_closedBall_zero_iff.mpr
    rw [Prod.norm_def] at hv ⊢
    exact (max_le_max le_rfl hwv).trans hv
  have hd : dist (z,w) (z,v) ≤ v i := by
    rw [Prod.dist_eq]
    refine max_le ((dist_self z).trans_le (hn i)) ((dist_pi_le_iff (hn i)).mpr fun j => ?_)
    by_cases e : j = i
    · simp [e,w,Real.dist_eq,abs_of_nonneg (hn i)]
    · simpa [e,w] using hn i
  have e := (dist_le_pi_dist (F z w) (F z v) i).trans
    ((hl.dist_le_mul _ hm _ (mem_closedBall_zero_iff.mpr hv)).trans
      (mul_le_mul_of_nonneg_left hd L.toNNReal.coe_nonneg))
  rw [Real.dist_eq] at e
  linarith only [ha',(le_abs_self _).trans e]

theorem fibre_rate (hc : ContDiff ℝ 1 u) (he : ExactRate F u)
    (hx : x ∈ box) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (i : Axis) :
    HasDerivAt (fun s => u (line x s) i) (F (line x t) (u (line x t)) i) t :=
  (hasDerivAt_pi.mp (rate_along hc x t) i).congr_deriv (he _ (line_box hx ht) i)

theorem fibre_total (hb : Balanced F) (hc : ContDiff ℝ 1 u) (he : ExactRate F u)
    (hx : x ∈ box) : (∑ i, u x i) = ∑ i, u (line x 0) i := by
  let s := fun t => ∑ i, u (line x t) i
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt s 0 t := by
    have h := HasDerivAt.sum (u := Finset.univ) (fun i _ => fibre_rate hc he hx t ht i)
    exact h.congr_deriv (hb _ (line_box hx ht) _)
  have hv : ContinuousOn s (Icc 0 1) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hw : ∀ t ∈ _root_.interior (Icc (0:ℝ) 1),
      HasDerivWithinAt s 0 (_root_.interior (Icc (0:ℝ) 1)) t :=
    fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt
  have hl := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..) hv hw (fun _ _ => le_rfl)
  have hr := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..) hv hw (fun _ _ => le_rfl)
  have hm : x 0 ∈ Icc (0:ℝ) 1 := ⟨hx.1,hx.2.1⟩
  have hz := left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have h : s (x 0) = s 0 := le_antisymm (hr hz hm hx.1) (hl hz hm hx.1)
  simpa only [s,line_self] using h

/-- At a first contact time, the integrating factor on the preceding
interval gives a strictly positive lower bound for the touching component. -/
theorem fibre_positive (hf : ContDiff ℝ 1 (fun z : X × Vec => F z.1 z.2))
    (ha : Inward F) (hc : ContDiff ℝ 1 u) (he : ExactRate F u)
    (hx : x ∈ box) (hi : ∀ i, 0 < u (line x 0) i) :
    ∀ i, 0 < u x i := by
  let v : ℝ → Vec := fun t => u (line x t)
  have cl : Continuous (line x) := continuous_pi fun j => by
    cases j using Fin.cases
    · exact continuous_id
    · exact continuous_const
  have cv : Continuous v := hc.continuous.comp cl
  obtain ⟨R,hR⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (cl.prodMk cv).continuousOn
  obtain ⟨K,hK⟩ := inward_decay hf ha R
  let bad := ⋃ i : Axis, {t | v t i ≤ 0}
  have cb : IsClosed bad :=
    isClosed_iUnion_of_finite fun i => isClosed_le ((continuous_apply i).comp cv) continuous_const
  intro j
  by_contra! hn
  have ne : (Icc (0:ℝ) 1 ∩ bad).Nonempty :=
    ⟨x 0,⟨hx.1,hx.2.1⟩,mem_iUnion_of_mem j (show v (x 0) j ≤ 0 by
      simpa only [v,line_self] using hn)⟩
  obtain ⟨b,⟨hb,hbad⟩,hmin⟩ := (isCompact_Icc.inter_right cb).exists_isLeast ne
  obtain ⟨i,hi'⟩ := mem_iUnion.mp hbad
  change v b i ≤ 0 at hi'
  have hpos (t : ℝ) (ht : t ∈ Ioo (0:ℝ) b) (k : Axis) : 0 ≤ v t k := by
    by_contra! e
    exact (not_le.mpr ht.2) (hmin ⟨⟨ht.1.le,ht.2.le.trans hb.2⟩,
      mem_iUnion_of_mem k e.le⟩)
  let g := fun t => Real.exp (K*t) * v t i
  let d := fun t => Real.exp (K*t) * (K * v t i + F (line x t) (v t) i)
  have cg : Continuous g :=
    ((continuous_const.mul continuous_id).rexp).mul ((continuous_apply i).comp cv)
  have dg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt g (d t) t := by
    have h := ((hasDerivAt_id' t).const_mul (K:ℝ)).exp.mul (fibre_rate hc he hx t ht i)
    apply h.congr_deriv
    dsimp only [d,v]
    ring
  have hm : MonotoneOn g (Icc (0:ℝ) b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Icc ..) cg.continuousOn
    · intro t ht
      exact (dg t (Icc_subset_Icc_right hb.2 (interior_subset ht))).hasDerivWithinAt
    intro t ht
    rw [interior_Icc] at ht
    have h1 : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le.trans hb.2⟩
    exact mul_nonneg (Real.exp_pos _).le
      (hK _ (line_box hx h1) (v t) (hR t h1) (hpos t ht) i)
  have initial : 0 < g 0 := mul_pos (Real.exp_pos _) (hi i)
  have final : g b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hi'
  exact (not_lt.mpr final) (initial.trans_le (hm (left_mem_Icc.mpr hb.1)
    (right_mem_Icc.mpr hb.1) hb.1))

theorem invariant {F : Law} {u : Profile}
    (hf : ContDiff ℝ 1 (fun z : X × Vec => F z.1 z.2)) (hb : Balanced F)
    (ha : Inward F) (hc : ContDiff ℝ 1 u) (he : ExactRate F u)
    (hi : ∀ x ∈ box, x 0 = 0 → ∀ i, 0 < u x i) {x : X} (hx : x ∈ box) :
    (∀ i, 0 < u x i) ∧ (∑ i, u x i) = ∑ i, u (line x 0) i :=
  ⟨fibre_positive hf ha hc he hx (hi _ (line_box hx (left_mem_Icc.mpr zero_le_one)) rfl),
    fibre_total hb hc he hx⟩

end Kasumi.Continuum.Chamber
end

#print axioms Kasumi.Continuum.Chamber.inward_decay
#print axioms Kasumi.Continuum.Chamber.fibre_rate
#print axioms Kasumi.Continuum.Chamber.fibre_total
#print axioms Kasumi.Continuum.Chamber.fibre_positive
#print axioms Kasumi.Continuum.Chamber.invariant
