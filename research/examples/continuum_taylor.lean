import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform linearization of the rate along a time-dependent trial path. -/
noncomputable section
namespace Kasumi.Continuum.Param
open Set Filter Topology

variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The graph of a time-dependent sensitivity acts on a perturbation by
pairing that perturbation with its predicted change in state. -/
theorem graph_continuous {T : Type} [TopologicalSpace T] {w : T → P →L[ℝ] V}
    (hw : Continuous w) :
    Continuous (fun t => (ContinuousLinearMap.id ℝ P).prod (w t)) := by
  have h (t : T) : (ContinuousLinearMap.id ℝ P).prod (w t) =
      ContinuousLinearMap.inl ℝ P V + (ContinuousLinearMap.inr ℝ P V).comp (w t) := by
    apply ContinuousLinearMap.ext
    intro x
    simp
  simp_rw [h]
  exact continuous_const.add (continuous_const.clm_comp hw)

theorem compact_remainder {T : Type} [TopologicalSpace T] [CompactSpace T]
    {g : T → P → V} {L : T → P → P →L[ℝ] V}
    (gd : ∀ t h, HasFDerivAt (g t) (L t h) h)
    (gl : Continuous (fun z : P × T => L z.2 z.1)) {e : ℝ} (he : 0 < e) :
    ∀ᶠ h in 𝓝 (0:P), ∀ u, ‖g u h - g u 0 - L u 0 h‖ ≤ e * ‖h‖ := by
  let U := {z : P × T | ‖L z.2 z.1 - L z.2 0‖ < e}
  have ho : IsOpen U := isOpen_lt
    (gl.sub (gl.comp (continuous_const.prodMk continuous_snd))).norm continuous_const
  have hz : ({0} : Set P) ×ˢ (univ : Set T) ⊆ U := by
    rintro ⟨h,t⟩ ⟨(rfl : h = 0),_⟩
    simpa [U] using he
  obtain ⟨s,b,hs,_,h0,hb,hi⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ ho hz
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds (singleton_subset_iff.mp h0))
  filter_upwards [Metric.ball_mem_nhds (0:P) hr] with h hh
  intro u
  have hl (x : P) (hx : x ∈ Metric.ball 0 r) : ‖L u x - L u 0‖ ≤ e :=
    le_of_lt (hi (a := (x,u)) ⟨hsub hx,hb (mem_univ u)⟩)
  have m := (convex_ball (0:P) r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun x _ => (gd u x).hasFDerivWithinAt) hl (Metric.mem_ball_self hr) hh
  simpa only [sub_zero] using m

/-- A common radius for all times follows from compactness of the clock,
even if neither parameter nor state space is finite dimensional. -/
theorem remainder {f : P → ℝ → V → V} {D : P → ℝ → V → (P × V →L[ℝ] V)}
    (hf : ∀ p t v, HasFDerivAt (fun z : P × V => f z.1 t z.2) (D p t v) (p,v))
    (hc : Continuous (fun z : (P × ℝ) × V => D z.1.1 z.1.2 z.2)) (p : P)
    {y : ℝ → V} {w : ℝ → P →L[ℝ] V}
    (hy : ContinuousOn y (Icc 0 1)) (hw : ContinuousOn w (Icc 0 1))
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ h in 𝓝 (0:P), ∀ t ∈ Icc (0:ℝ) 1,
      dist (f p t (y t) + D p t (y t) (h, w t h)) (f (p+h) t (y t + w t h)) ≤ e * ‖h‖ := by
  let T := ↥(Icc (0:ℝ) 1)
  let A (t : T) := (ContinuousLinearMap.id ℝ P).prod (w t)
  let g (t : T) (h : P) := f (p+h) t (y t + w t h)
  let L (t : T) (h : P) := (D (p+h) t (y t + w t h)).comp (A t)
  have gd (t : T) (h : P) : HasFDerivAt (g t) (L t h) h :=
    (hf (p+h) t (y t + w t h)).comp (g := fun z : P × V => f z.1 t z.2)
      (g' := D (p+h) t (y t + w t h)) h ((A t).hasFDerivAt.const_add (p,y t))
  have wo : Continuous (fun t : T => w t) := hw.restrict
  have yo : Continuous (fun t : T => y t) := hy.restrict
  have gl : Continuous (fun z : P × T => L z.2 z.1) := by
    have c : Continuous (fun z : P × T => ((p+z.1,(z.2:ℝ)),y z.2 + w z.2 z.1)) :=
      ((continuous_const.add continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)).prodMk
        ((yo.comp continuous_snd).add ((wo.comp continuous_snd).clm_apply continuous_fst))
    exact (hc.comp c).clm_comp ((graph_continuous wo).comp continuous_snd)
  filter_upwards [compact_remainder gd gl he] with h hh
  intro t ht
  rw [dist_comm,dist_eq_norm,sub_add_eq_sub_sub]
  simpa [g,L,A] using hh ⟨t,ht⟩

end Kasumi.Continuum.Param
end

#print axioms Kasumi.Continuum.Param.graph_continuous
#print axioms Kasumi.Continuum.Param.compact_remainder
#print axioms Kasumi.Continuum.Param.remainder
