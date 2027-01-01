import EvolveMotionFlow

/-! Linearized equation on continuous linear maps. This step preserves
the spatial Lipschitz constant of the nonlinear vector field. -/
noncomputable section
namespace Kasumi.Continuum.Param
open EvolveMotion Set Filter Topology
open scoped NNReal

variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : P → ℝ → V → V} {D : P → ℝ → V → (P × V →L[ℝ] V)} {y : P → ℝ → V}

def tangent (D : P → ℝ → V → (P × V →L[ℝ] V)) (y : P → ℝ → V)
    (p : P) (t : ℝ) (A : P →L[ℝ] V) : P →L[ℝ] V :=
  let d := D p t (y p t)
  d.comp (ContinuousLinearMap.inl ℝ P V) + (d.comp (ContinuousLinearMap.inr ℝ P V)).comp A

theorem action (p : P) (t : ℝ) (A : P →L[ℝ] V) (h : P) :
    tangent D y p t A h = D p t (y p t) (h,A h) := by
  change D p t (y p t) (h,0) + D p t (y p t) (0,A h) = _
  rw [← map_add]
  simp

theorem tangent_lip
    (hf : ∀ p t v, HasFDerivAt (fun z : P × V => f z.1 t z.2) (D p t v) (p,v))
    {p : P} {K : ℝ≥0} (hs : Spatial (f p) K 0 1) :
    Spatial (tangent D y p) K 0 1 := by
  intro t ht
  let d := D p t (y p t)
  let a := d.comp (ContinuousLinearMap.inr ℝ P V)
  have ha : HasFDerivAt (f p t) a (y p t) := by
    exact (hf p t (y p t)).comp (y p t)
      ((hasFDerivAt_const p (y p t)).prodMk (hasFDerivAt_id _))
  have hb := ha.le_of_lipschitz (hs t ht)
  apply LipschitzWith.of_dist_le_mul
  intro A B
  change dist (_ + a.comp A) (_ + a.comp B) ≤ _
  rw [dist_add_left,dist_eq_norm,dist_eq_norm,← ContinuousLinearMap.comp_sub]
  exact (a.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

theorem tangent_continuous
    (hc : Continuous (fun z : (P × ℝ) × V => D z.1.1 z.1.2 z.2))
    (hy : ContinuousOn (fun z : P × ℝ => y z.1 z.2) (univ ×ˢ Icc (0:ℝ) 1)) :
    ContinuousOn (fun z : (P × ℝ) × (P →L[ℝ] V) => tangent D y z.1.1 z.1.2 z.2)
      ((univ ×ˢ Icc (0:ℝ) 1) ×ˢ univ) := by
  have h : ContinuousOn (fun z : (P × ℝ) × (P →L[ℝ] V) => D z.1.1 z.1.2 (y z.1.1 z.1.2))
      ((univ ×ˢ Icc (0:ℝ) 1) ×ˢ univ) :=
    hc.comp_continuousOn (continuousOn_fst.prodMk (hy.comp continuousOn_fst fun _ hz => hz.1))
  exact (h.clm_comp continuousOn_const).add ((h.clm_comp continuousOn_const).clm_comp continuousOn_snd)

theorem variation_track {p : P} {w : ℝ → P →L[ℝ] V}
    (hy : Track (f p) 0 1 (y p)) (hw : Track (tangent D y p) 0 1 w)
    (h : P) {d : ℝ}
    (he : ∀ t ∈ Icc (0:ℝ) 1, dist (f p t (y p t) + D p t (y p t) (h,w t h))
      (f (p+h) t (y p t + w t h)) ≤ d) :
    Approx (f (p+h)) 0 1 (fun t => y p t + w t h)
      (fun t => f p t (y p t) + D p t (y p t) (h,w t h)) d := by
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun s => y p s + w s h)
        (f p t (y p t) + D p t (y p t) (h,w t h)) (Icc 0 1) t := by
    have e := (hw t ht).clm_apply ((hasDerivAt_const t h).hasDerivWithinAt)
    rw [map_zero, add_zero, action] at e
    exact (hy t ht).add e
  exact ⟨fun t ht => (hd t ht).continuousWithinAt,
    fun t ht => (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht),
    fun t ht => he t (Ico_subset_Icc_self ht)⟩

theorem scale_bound (d K a : ℝ) :
    gronwallBound (d*a) K (d*a) 1 = gronwallBound d K d 1 * a := by
  unfold gronwallBound
  split <;> ring


/-- Freeze the integration clock when differentiating in parameters and state. -/
def frozen (f : P → ℝ → V → V) (p : P) (t : ℝ) (v : V) : P × V →L[ℝ] V :=
  (fderiv ℝ (fun z : (P × ℝ) × V => f z.1.1 z.1.2 z.2) ((p,t),v)).comp
    (((ContinuousLinearMap.fst ℝ P V).prod 0).prod (ContinuousLinearMap.snd ℝ P V))

theorem frozen_diff (hf : ContDiff ℝ 1 (fun z : (P × ℝ) × V => f z.1.1 z.1.2 z.2))
    (p : P) (t : ℝ) (v : V) :
    HasFDerivAt (fun z : P × V => f z.1 t z.2) (frozen f p t v) (p,v) :=
  ((hf.differentiable le_rfl ((p,t),v)).hasFDerivAt).comp (f := fun z : P × V => ((z.1,t),z.2)) (p,v)
    (((hasFDerivAt_fst (𝕜 := ℝ) (p := (p,v))).prodMk (hasFDerivAt_const t (p,v))).prodMk hasFDerivAt_snd)

theorem frozen_continuous (hf : ContDiff ℝ 1 (fun z : (P × ℝ) × V => f z.1.1 z.1.2 z.2)) :
    Continuous (fun z : (P × ℝ) × V => frozen f z.1.1 z.1.2 z.2) :=
  (hf.continuous_fderiv le_rfl).clm_comp continuous_const

end Kasumi.Continuum.Param
end

#print axioms Kasumi.Continuum.Param.action
#print axioms Kasumi.Continuum.Param.tangent_lip
#print axioms Kasumi.Continuum.Param.tangent_continuous
#print axioms Kasumi.Continuum.Param.variation_track
#print axioms Kasumi.Continuum.Param.scale_bound
#print axioms Kasumi.Continuum.Param.frozen_diff
#print axioms Kasumi.Continuum.Param.frozen_continuous
