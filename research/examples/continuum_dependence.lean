import EvolveMotionFlow

/-! Joint dependence of Banach-valued trajectories on time and parameters.
The Lipschitz constant in the state can grow with the parameter. Only
its local uniformity and joint continuity along the strip are needed. -/
noncomputable section
namespace Kasumi.Continuum.Param
open EvolveMotion Set Filter Topology
open scoped NNReal

theorem small (K : ℝ≥0) {e : ℝ} (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ gronwallBound d K d 1 < e := by
  have hc : Continuous (fun d => gronwallBound d K d 1) := by
    by_cases hk : (K : ℝ) = 0
    · simp only [hk,gronwallBound_K0]
      exact continuous_id.add (continuous_id.mul continuous_const)
    simp only [gronwallBound_of_K_ne_0 hk]
    exact (continuous_id.mul continuous_const).add
      ((continuous_id.div_const _).mul continuous_const)
  have hv : ∀ᶠ d in 𝓝 (0:ℝ), gronwallBound d K d 1 < e :=
    hc.continuousAt.tendsto.eventually_lt_const (by simpa [gronwallBound_ε0_δ0] using he)
  exact (eventually_mem_nhdsWithin.and
    (hv.filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))).exists

theorem time_bound (K : ℝ≥0) {d t : ℝ} (hd : 0 < d) (ht : t ≤ 1) :
    gronwallBound d K d t ≤ gronwallBound d K d 1 := by
  by_cases hk : (K : ℝ) = 0
  · simp only [hk,gronwallBound_K0]
    exact add_le_add_left (mul_le_mul_of_nonneg_left ht hd.le) _
  have h := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht K.coe_nonneg)
  simp only [gronwallBound_of_K_ne_0 hk]
  exact add_le_add (mul_le_mul_of_nonneg_left h hd.le)
    (mul_le_mul_of_nonneg_left (sub_le_sub_right h _) (div_nonneg hd.le K.coe_nonneg))

variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : P → ℝ → V → V} {y : P → ℝ → V}

def LocalControl (f : P → ℝ → V → V) :=
  ∀ p : P, ∃ K : ℝ≥0, ∀ᶠ q in 𝓝 p, Spatial (f q) K 0 1

omit [NormedSpace ℝ P] [NormedSpace ℝ V] in
/-- The perturbed vector field is tested along one fixed trajectory.
Compactness is needed only in the one-dimensional time variable. -/
theorem along_path (hc : ContinuousOn (fun z : (P × ℝ) × V => f z.1.1 z.1.2 z.2)
    ((univ ×ˢ Icc (0:ℝ) 1) ×ˢ univ)) (p : P)
    {u : ℝ → V} (hu : ContinuousOn u (Icc 0 1)) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ q in 𝓝 p, ∀ t ∈ Icc (0:ℝ) 1, dist (f p t (u t)) (f q t (u t)) < d := by
  let I := Icc (0:ℝ) 1
  have cy : ContinuousOn (fun z : P × ℝ => u z.2) (univ ×ˢ I) :=
    hu.comp continuousOn_snd fun _ h => h.2
  have ca : ContinuousOn (fun z : P × ℝ => f p z.2 (u z.2)) (univ ×ˢ I) :=
    hc.comp ((continuousOn_const.prodMk continuousOn_snd).prodMk cy)
      (fun _ h => ⟨⟨trivial,h.2⟩,trivial⟩)
  have cb : ContinuousOn (fun z : P × ℝ => f z.1 z.2 (u z.2)) (univ ×ˢ I) :=
    hc.comp (continuousOn_id.prodMk cy) (fun _ h => ⟨h,trivial⟩)
  have hv (s : ℝ) (hs : s ∈ I) :
      ∀ᶠ z : P × ℝ in 𝓝 (p,s), z.2 ∈ I →
        dist (f p z.2 (u z.2)) (f z.1 z.2 (u z.2)) < d := by
    have ha := Metric.tendsto_nhds.mp (ca (p,s) ⟨trivial,hs⟩) _ (half_pos hd)
    have hb := Metric.tendsto_nhds.mp (cb (p,s) ⟨trivial,hs⟩) _ (half_pos hd)
    filter_upwards [eventually_nhdsWithin_iff.mp (ha.and hb)] with z hz hz'
    obtain ⟨a,b⟩ := hz ⟨trivial,hz'⟩
    exact (dist_triangle_right _ _ (f p s (u s))).trans_lt
      ((add_lt_add a b).trans_eq (add_halves d))
  exact (isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun q t => t ∈ I → dist (f p t (u t)) (f q t (u t)) < d)
    hv).mono fun _ h t ht => h t ht ht

omit [NormedSpace ℝ P] in
theorem nearby (h : LocalControl f)
    (hc : ContinuousOn (fun z : (P × ℝ) × V => f z.1.1 z.1.2 z.2)
      ((univ ×ˢ Icc (0:ℝ) 1) ×ˢ univ))
    (hi : Continuous (fun p => y p 0)) (hy : ∀ p, Track (f p) 0 1 (y p))
    (p : P) {e : ℝ} (he : 0 < e) :
    ∀ᶠ q in 𝓝 p, ∀ t ∈ Icc (0:ℝ) 1, dist (y q t) (y p t) < e := by
  obtain ⟨K,hK⟩ := h p
  obtain ⟨d,hd,hb⟩ := small K he
  have a := exact_track (hy p)
  filter_upwards [hK,Metric.tendsto_nhds.mp (hi.tendsto p) _ hd,
    along_path hc p a.cont hd] with q hq hiq hv
  intro t ht
  have ha := change_velocity (v := f q) (η := d) a
    (fun s hs => (hv s (Ico_subset_Icc_self hs)).le)
  have hdist := EvolveMotion.error hq (hy q) ha hiq.le ht
  rw [zero_add,sub_zero] at hdist
  exact hdist.trans_lt ((time_bound K hd ht.2).trans_lt hb)

omit [NormedSpace ℝ P] in
theorem joint (h : LocalControl f)
    (hc : ContinuousOn (fun z : (P × ℝ) × V => f z.1.1 z.1.2 z.2)
      ((univ ×ˢ Icc (0:ℝ) 1) ×ˢ univ))
    (hi : Continuous (fun p => y p 0)) (hy : ∀ p, Track (f p) 0 1 (y p)) :
    ContinuousOn (fun z : P × ℝ => y z.1 z.2) (univ ×ˢ Icc (0:ℝ) 1) := by
  rintro ⟨p,t⟩ ht
  have cy : ContinuousOn (fun z : P × ℝ => y p z.2) (univ ×ˢ Icc (0:ℝ) 1) :=
    (exact_track (hy p)).cont.comp continuousOn_snd fun _ h => h.2
  refine Metric.tendsto_nhds.mpr fun e he => ?_
  have hp : Tendsto Prod.fst (𝓝[univ ×ˢ Icc (0:ℝ) 1] (p,t)) (𝓝 p) :=
    continuousWithinAt_fst
  filter_upwards [hp.eventually (nearby h hc hi hy p (half_pos he)),
    Metric.tendsto_nhds.mp (cy (p,t) ht) _ (half_pos he),
    eventually_mem_nhdsWithin] with z hz hzt hi'
  exact (dist_triangle _ (y p z.2) _).trans_lt
    ((add_lt_add (hz z.2 hi'.2) hzt).trans_eq (add_halves e))

end Kasumi.Continuum.Param
end
#print axioms Kasumi.Continuum.Param.small
#print axioms Kasumi.Continuum.Param.time_bound
#print axioms Kasumi.Continuum.Param.along_path
#print axioms Kasumi.Continuum.Param.nearby
#print axioms Kasumi.Continuum.Param.joint
