import continuum_variation
import continuum_dependence
import continuum_taylor

/-! Differentiability of a parameter-dependent flow on a finite interval.
The variational trajectory is constructed from the differential of the
vector field and the initial data. The proof never differentiates a
solution before establishing that derivative by a residual estimate. -/
noncomputable section
namespace Kasumi.Continuum.Param
open EvolveMotion Set Filter Topology
open scoped NNReal

variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : P → ℝ → V → V} {y : P → ℝ → V} {g : P → V}
  {D : P → ℝ → V → (P × V →L[ℝ] V)}

theorem endpoint_derivative
    (hf : ∀ p t v, HasFDerivAt (fun z : P × V => f z.1 t z.2) (D p t v) (p,v))
    (hc : Continuous (fun z : (P × ℝ) × V => D z.1.1 z.1.2 z.2))
    (hk : LocalControl f) (hi : ∀ p, y p 0 = g p) (hy : ∀ p, Track (f p) 0 1 (y p))
    {p : P} {w : ℝ → P →L[ℝ] V}
    (hw : Track (tangent D y p) 0 1 w) (hg : HasFDerivAt g (w 0) p) :
    HasFDerivAt (fun z => y z 1) (w 1) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro e he
  obtain ⟨K,hK⟩ := hk p
  obtain ⟨d,hd,hde⟩ := small K he
  have hl : Tendsto (fun h : P => p+h) (𝓝 0) (𝓝 p) := by
    simpa using (continuous_const.add continuous_id : Continuous (fun h => p+h)).tendsto 0
  have h₀ := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hg).def hd
  have ha := remainder hf hc p (exact_track (hy p)).cont (exact_track hw).cont hd
  filter_upwards [hl.eventually hK,h₀,ha] with h hs hg' hr
  have hstart : dist (y (p+h) 0) (y p 0 + w 0 h) ≤ d * ‖h‖ := by
    rw [hi,hi,dist_eq_norm,← sub_sub]
    exact hg'
  have hbound := error hs (hy (p+h)) (variation_track (hy p) hw h hr)
    hstart (right_mem_Icc.mpr zero_le_one)
  rw [sub_zero,scale_bound,dist_eq_norm,← sub_sub] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right hde.le (norm_nonneg h))

variable [CompleteSpace V]

omit [NormedSpace ℝ P] in
theorem trajectories (hk : LocalControl f)
    (hf : ContinuousOn (fun z : (P × ℝ) × V => f z.1.1 z.1.2 z.2)
      ((univ ×ˢ Icc (0:ℝ) 1) ×ˢ univ)) (g : P → V) :
    ∃ y : P → ℝ → V, (∀ p, y p 0 = g p) ∧ (∀ p, Track (f p) 0 1 (y p)) := by
  have h (p : P) : ∃ z, z 0 = g p ∧ Track (f p) 0 1 z := by
    obtain ⟨K,hK⟩ := hk p
    apply exists_track zero_le_one hK.self_of_nhds _ (g p)
    intro v
    exact hf.comp ((continuousOn_const.prodMk continuousOn_id).prodMk continuousOn_const)
      fun _ ht => ⟨⟨mem_univ _,ht⟩,mem_univ _⟩
  choose z hz using h
  exact ⟨z,fun p => (hz p).1,fun p => (hz p).2⟩

/-- The terminal state is jointly C¹ in all parameters. The parameter
can itself be the requested physical time, through a rescaled clock. -/
theorem smooth_endpoint (hk : LocalControl f)
    (hf : ContDiff ℝ 1 (fun z : (P × ℝ) × V => f z.1.1 z.1.2 z.2))
    (hg : ContDiff ℝ 1 g) (hi : ∀ p, y p 0 = g p) (hy : ∀ p, Track (f p) 0 1 (y p)) :
    ContDiff ℝ 1 (fun p => y p 1) := by
  have hc := joint hk hf.continuous.continuousOn (y := y)
    (by simp_rw [hi]; exact hg.continuous) hy
  have hd := frozen_diff hf
  have hb := frozen_continuous hf
  have ht := tangent_continuous hb hc
  have hl : LocalControl (tangent (frozen f) y) := by
    intro p
    obtain ⟨K,hK⟩ := hk p
    exact ⟨K,hK.mono fun _ h => tangent_lip hd h⟩
  obtain ⟨w,hw,hv⟩ := trajectories hl ht (fderiv ℝ g)
  have hwc := joint hl ht (y := w)
    (by simp_rw [hw]; exact hg.continuous_fderiv le_rfl) hv
  have ha (p : P) : HasFDerivAt (fun z => y z 1) (w p 1) p :=
    endpoint_derivative hd hb hk hi hy (hv p) (by rw [hw]; exact (hg.differentiable le_rfl p).hasFDerivAt)
  refine contDiff_one_iff_fderiv.mpr ⟨fun p => (ha p).differentiableAt,?_⟩
  rw [show fderiv ℝ (fun p => y p 1) = (fun p => w p 1) from funext fun p => (ha p).fderiv]
  exact hwc.comp_continuous (continuous_id.prodMk continuous_const)
    (fun _ => ⟨mem_univ _,right_mem_Icc.mpr zero_le_one⟩)

end Kasumi.Continuum.Param
end
#print axioms Kasumi.Continuum.Param.endpoint_derivative
#print axioms Kasumi.Continuum.Param.trajectories
#print axioms Kasumi.Continuum.Param.smooth_endpoint
