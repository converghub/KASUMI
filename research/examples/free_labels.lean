import free_pde

/-!
Differentiating a prescribed placement on a measurable set. For a fixed
direction almost every label admits returns along a sequence of translations
in that direction. This deals also with boundaries of positive volume.
-/
noncomputable section
namespace Kasumi.FreeBoundary.Motion
open Coupled Set MeasureTheory Filter
open scoped Topology Pointwise

/-- A positive-volume subset that never returns along any translation in
a given tail would contradict the neighbourhood theorem for differences. -/
theorem label_returns {K : Set Vec} (hK : MeasurableSet K) {u : ℕ → Vec}
    (hu : Tendsto u atTop (𝓝 0)) :
    ∀ᵐ x ∂volume.restrict K, ∃ᶠ n in atTop, x + u n ∈ K := by
  let bad (n : ℕ) := K ∩ ⋂ m ≥ n, {x : Vec | x + u m ∉ K}
  have hm (n : ℕ) : MeasurableSet (bad n) := by
    refine hK.inter (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => ?_)
    exact (hK.preimage (measurable_id.add_const (u m))).compl
  have hz (n : ℕ) : volume (bad n) = 0 := by
    by_contra ne
    have h := Measure.sub_mem_nhds_zero_of_addHaar_pos volume (bad n) (hm n) (pos_of_ne_zero ne)
    obtain ⟨m,hmn,hsub⟩ := ((eventually_ge_atTop n).and (hu.eventually h)).exists
    obtain ⟨y,hy,x,hx,he⟩ := Set.mem_sub.mp hsub
    apply (mem_iInter₂.mp hx.2 m hmn : x + u m ∉ K)
    rw [← he, add_sub_cancel]
    exact hy.1
  rw [ae_iff, Measure.restrict_apply' hK]
  refine measure_mono_null ?_ (measure_iUnion_null hz)
  rintro x ⟨hn,hx⟩
  change ¬ (∃ᶠ n in atTop, x + u n ∈ K) at hn
  obtain ⟨n,hn⟩ := eventually_atTop.mp (not_frequently.mp hn)
  exact mem_iUnion.mpr ⟨n, hx, mem_iInter₂.mpr hn⟩

/-- Two differentiable maps agreeing on the region have equal derivatives
in a prescribed direction almost everywhere on that region. -/
theorem label_direction {K : Set Vec} (hK : MeasurableSet K) {f g : Vec → Vec}
    (he : EqOn f g K) (e : Vec) :
    ∀ᵐ x ∂volume.restrict K, DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
      fderiv ℝ f x e = fderiv ℝ g x e := by
  let d (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hn : Tendsto d atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hd, Eventually.of_forall fun n => ?_⟩
    change 1 / ((n : ℝ) + 1) ≠ 0
    positivity
  have hv : Tendsto (fun n => d n • e) atTop (𝓝 0) := by
    simpa only [zero_smul] using hd.smul_const e
  filter_upwards [label_returns hK hv, ae_restrict_mem hK] with x hr hx
  intro hf hg
  let ray := fun s : ℝ => x + s • e
  have hl : HasDerivAt ray e 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add x
  have limit (v : Vec → Vec) (h : DifferentiableAt ℝ v x) :
      HasDerivAt (v ∘ ray) (fderiv ℝ v x e) 0 := by
    have h₀ : ray 0 = x := by simp [ray]
    have h' : HasFDerivAt v (fderiv ℝ v x) (ray 0) := by rw [h₀]; exact h.hasFDerivAt
    exact h'.comp_hasDerivAt 0 hl
  refine tendsto_nhds_unique_of_frequently_eq
    ((limit f hf).tendsto_slope_zero.comp hn) ((limit g hg).tendsto_slope_zero.comp hn) ?_
  apply hr.mono
  intro n h
  simp only [Function.comp_apply, ray, zero_add, zero_smul, add_zero, he hx, he h]

theorem match_gradient {m n : Motion} {b : Body} {c t : ℝ} (h : m.Regular b c t)
    (he : EqOn (m.pos t) (n.pos t) b.region) (hn : Differentiable ℝ (n.pos t)) :
    ∀ᵐ x ∂b.vol, m.F t x = n.F t x := by
  have hdir := ae_all_iff.mpr (fun j : Axis =>
    label_direction b.compact.measurableSet he (Pi.single j 1))
  filter_upwards [hdir,h.orientation] with x dx hj
  have hd : DifferentiableAt ℝ (m.pos t) x := by
    by_contra hk
    have hf : m.F t x = 0 := by
      funext i j
      simp [F,Evolve.Solid.gradient,fderiv_zero_of_not_differentiableAt hk]
    have hz : Matrix.of (m.F t x) = 0 := by rw [hf]; rfl
    rw [J,jac,hz,Matrix.det_zero (n := Axis) ⟨0⟩] at hj
    exact lt_irrefl _ hj
  funext i j
  exact congrFun (dx j hd (hn x)) i

theorem gradient_of_eq {m : Motion} {b : Body} {c t r : ℝ} (h : m.Regular b c t)
    (hx : ∀ x ∈ b.region, m.pos t x = r • x) :
    ∀ᵐ x ∂b.vol, m.F t x = r • eye := by
  let g := fun x : Vec => r • x
  have he : EqOn (m.pos t) g b.region := fun x h => hx x h
  let n : Motion := ⟨fun _ => g,fun _ _ => 0⟩
  have hg' : Differentiable ℝ g := differentiable_id.const_smul _
  filter_upwards [match_gradient (n := n) h he hg'] with x hx'
  rw [hx']
  have hg : HasFDerivAt g (r • ContinuousLinearMap.id ℝ Vec) x :=
    (hasFDerivAt_id x).const_smul r
  funext i j
  unfold F Evolve.Solid.gradient
  change fderiv ℝ g x (Pi.single j 1) i = _
  rw [hg.fderiv]
  simp [eye,Pi.single_apply,eq_comm]

end Kasumi.FreeBoundary.Motion
end
#print axioms Kasumi.FreeBoundary.Motion.label_returns
#print axioms Kasumi.FreeBoundary.Motion.label_direction
#print axioms Kasumi.FreeBoundary.Motion.match_gradient
#print axioms Kasumi.FreeBoundary.Motion.gradient_of_eq
