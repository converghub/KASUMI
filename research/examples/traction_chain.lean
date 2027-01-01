import free_pde

/-! A moving test parameter can be handled by the momentum and mass
equations at the frozen parameter. The parameter derivative alone needs
joint continuity. No time derivative of velocity is used. -/
noncomputable section
namespace Kasumi.FreeBoundary.Traction
open Coupled MeasureTheory Set Filter
open scoped Topology

theorem parameter_increment {f g : ℝ → ℝ} (h : ∀ q, HasDerivAt f (g q) q) (u v : ℝ) :
    ∃ q ∈ Icc (min u v) (max u v), f v - f u = (v-u) * g q := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (h x).continuousAt
  rcases lt_trichotomy u v with hl|rfl|hr
  · obtain ⟨q,hq,he⟩ := exists_hasDerivAt_eq_slope f g hl hc.continuousOn (fun x _ => h x)
    simp only [min_eq_left hl.le,max_eq_right hl.le]
    refine ⟨q,⟨hq.1.le,hq.2.le⟩,?_⟩
    rw [mul_comm]
    exact (div_eq_iff (sub_ne_zero.mpr hl.ne')).mp he.symm
  · exact ⟨u,by simp,by simp⟩
  · obtain ⟨q,hq,he⟩ := exists_hasDerivAt_eq_slope f g hr hc.continuousOn (fun x _ => h x)
    simp only [min_eq_right hr.le,max_eq_left hr.le]
    refine ⟨q,⟨hq.1.le,hq.2.le⟩,?_⟩
    linarith only [(div_eq_iff (sub_ne_zero.mpr hr.ne')).mp he.symm]

theorem diagonal {G D : ℝ → ℝ → ℝ} {w : ℝ → ℝ} {t a z : ℝ}
    (hs : HasDerivAt (fun s => G s (w t)) a t) (hw : HasDerivAt w z t)
    (hd : ∀ s q, HasDerivAt (G s) (D s q) q) (hc : Continuous (fun p : ℝ × ℝ => D p.1 p.2)) :
    HasDerivAt (fun s => G s (w s)) (a + z * D t (w t)) t := by
  choose ξ hξ hq using fun s => parameter_increment (hd s) (w t) (w s)
  have ha : Tendsto (fun s => min (w t) (w s)) (𝓝 t) (𝓝 (w t)) := by
    simpa only [min_self] using (tendsto_const_nhds (x := w t)).min hw.continuousAt.tendsto
  have hb : Tendsto (fun s => max (w t) (w s)) (𝓝 t) (𝓝 (w t)) := by
    simpa only [max_self] using (tendsto_const_nhds (x := w t)).max hw.continuousAt.tendsto
  have hx : Tendsto ξ (𝓝 t) (𝓝 (w t)) :=
    ha.squeeze hb (fun s => (hξ s).1) (fun s => (hξ s).2)
  have hp : Tendsto (fun s => D s (ξ s)) (𝓝[≠] t) (𝓝 (D t (w t))) :=
    ((hc.tendsto _).comp (tendsto_id.prodMk_nhds hx)).mono_left nhdsWithin_le_nhds
  rw [hasDerivAt_iff_tendsto_slope] at hs hw ⊢
  apply (hs.add (hw.mul hp)).congr'
  refine Eventually.of_forall fun s => ?_
  simp only [slope_def_field]
  rw [show G s (w s) = (w s - w t) * D s (ξ s) + G s (w t) from sub_eq_iff_eq_add.mp (hq s)]
  ring

theorem moving_integral {b : Body} {F D : ℝ → ℝ → Vec → ℝ} {w : ℝ → ℝ} {t a z : ℝ}
    (hs : HasDerivAt (fun s => ∫ x, F s (w t) x ∂b.mass) a t) (hw : HasDerivAt w z t)
    (hd : ∀ s q x, HasDerivAt (fun r => F s r x) (D s q x) q)
    (hf : ∀ s q, Continuous (F s q))
    (hc : Continuous (fun p : (ℝ × ℝ) × Vec => D p.1.1 p.1.2 p.2)) :
    HasDerivAt (fun s => ∫ x, F s (w s) x ∂b.mass) (a + z * ∫ x, D t (w t) x ∂b.mass) t := by
  refine diagonal (G := fun s q => ∫ x, F s q x ∂b.mass)
    (D := fun s q => ∫ x, D s q x ∂b.mass) hs hw ?_ ?_
  · intro s q
    exact compact_rate b.compact b.mass_inside q (F := F s) (D := D s) (hf s)
      (hc.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))
      (fun x r => hd s r x)
  · have h := continuous_parametric_integral_of_continuous
      (f := fun p : ℝ × ℝ => D p.1 p.2) (μ := b.mass) hc b.compact
    rw [Measure.restrict_eq_self_of_ae_mem b.mass_inside] at h
    exact h

end Kasumi.FreeBoundary.Traction
end
#print axioms Kasumi.FreeBoundary.Traction.parameter_increment
#print axioms Kasumi.FreeBoundary.Traction.diagonal
#print axioms Kasumi.FreeBoundary.Traction.moving_integral
