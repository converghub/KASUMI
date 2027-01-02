import medium_potential

/-! An additional volumetric energy singular as J⁻³ under compression.
Its force acts through the same material map and reference volume. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium.Global
open Coupled Material Set Metric Filter MeasureTheory
open Impact.Solid (cofactor)
open scoped RealInnerProductSpace Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : Kernel H) (b : Body)

def guard (q : H) : ℝ :=
  ∫ x, (vol L q x - 1)^4 / (vol L q x)^3 ∂b.vol

def guardSlope (J : ℝ) : ℝ := (J - 1)^3 * (J + 3) / J^4

def guardReaction (q : H) (x : Vec) : H :=
  guardSlope (vol L q x) • ∑ i, ∑ j, cofactor (matrix L q x) i j • basis L x i j

def guardForce (q : H) : H := ∫ x, guardReaction L q x ∂b.vol

theorem guard_nonneg {q : H} (hq : q ∈ Good L b.region) : 0 ≤ guard L b q := by
  refine integral_nonneg_of_ae (b.vol_inside.mono fun x hx => ?_)
  have := hq x hx
  positivity

theorem guardSlope_rate {J : ℝ} (hJ : 0 < J) :
    HasDerivAt (fun j : ℝ => (j - 1)^4 / j^3) (guardSlope J) J := by
  have h := hasDerivAt_id' J
  refine ((((h.sub_const 1).pow 4).div (h.pow 3) (pow_ne_zero _ hJ.ne'))).congr_deriv ?_
  unfold guardSlope
  field_simp
  ring

theorem guardReaction_work (q v : H) (x : Vec) :
    ⟪guardReaction L q x,v⟫ = guardSlope (vol L q x) *
      contract (cofactor (matrix L q x)) (spatial (displ L v) x) := by
  simp only [guardReaction,real_inner_smul_left,sum_inner,grad_displ,grad,contract]

theorem guard_density_rate {q : ℝ → H} {t : ℝ} {v : H} (hq : HasDerivAt q v t)
    {x : Vec} (hx : 0 < vol L (q t) x) :
    HasDerivAt (fun s => (vol L (q s) x - 1)^4 / (vol L (q s) x)^3)
      ⟪guardReaction L (q t) x,v⟫ t := by
  rw [guardReaction_work,grad_displ]
  exact (guardSlope_rate hx).comp t
    (Impact.Solid.cofactor_rate (fun s => matrix L (q s) x) t _ (grad_rate L hq x))

theorem smooth_guard_density {z : H × Vec} (hz : 0 < vol L z.1 z.2) :
    ContDiffAt ℝ 1 (fun w : H × Vec => (vol L w.1 w.2 - 1)^4 / (vol L w.1 w.2)^3) z := by
  have hv := (smooth_vol L).contDiffAt (x := z)
  exact ((hv.sub contDiffAt_const).pow 4).div (hv.pow 3) (pow_ne_zero _ hz.ne')

theorem smooth_guardReaction {z : H × Vec} (hz : 0 < vol L z.1 z.2) :
    ContDiffAt ℝ 1 (Function.uncurry (guardReaction L)) z := by
  have hv := (smooth_vol L).contDiffAt (x := z)
  have hs : ContDiffAt ℝ 1 (fun w : H × Vec => guardSlope (vol L w.1 w.2)) z :=
    (((hv.sub contDiffAt_const).pow 3).mul (hv.add contDiffAt_const)).div
      (hv.pow 4) (pow_ne_zero _ hz.ne')
  refine hs.smul ?_
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
  exact (smooth_cof L i j).contDiffAt.smul ((smooth_basis L i j).comp contDiff_snd).contDiffAt

theorem guard_lip {q : H} (hq : q ∈ Good L b.region) : NearLip (guard L b) q :=
  integral_lip (f := fun p x => (vol L p x - 1)^4 / (vol L p x)^3)
    b.compact b.vol_inside fun x hx => smooth_lip (smooth_guard_density L (z := (q,x)) (hq x hx))

theorem guard_integrable {q : H} (hq : q ∈ Good L b.region) :
    Integrable (fun x => (vol L q x - 1)^4 / (vol L q x)^3) b.vol := by
  apply ContinuousOn.integrableOn_compact b.compact
  intro x hx
  exact ((smooth_guard_density L (z := (q,x)) (hq x hx)).continuousAt.comp
    (show ContinuousAt (fun z => (q,z)) x from
      (continuous_const.prodMk continuous_id).continuousAt)).continuousWithinAt

variable [CompleteSpace H]

theorem guardForce_lip {q : H} (hq : q ∈ Good L b.region) : NearLip (guardForce L b) q :=
  integral_lip (f := guardReaction L) b.compact b.vol_inside fun x hx =>
    smooth_lip (smooth_guardReaction L (z := (q,x)) (hq x hx))

theorem integrated_guardReaction {q : H} (hq : q ∈ Good L b.region) (v : H) :
    ⟪guardForce L b q,v⟫ = ∫ x, ⟪guardReaction L q x,v⟫ ∂b.vol := by
  have hc : ContinuousOn (guardReaction L q) b.region := by
    intro x hx
    exact ((smooth_guardReaction L (z := (q,x)) (hq x hx)).continuousAt.comp
      (show ContinuousAt (fun z => (q,z)) x from
        (continuous_const.prodMk continuous_id).continuousAt)).continuousWithinAt
  have hi : Integrable (guardReaction L q) b.vol := hc.integrableOn_compact b.compact
  have he : (∫ x, ⟪v,guardReaction L q x⟫ ∂b.vol) = ⟪v,guardForce L b q⟫ :=
    (innerSL ℝ v).integral_comp_comm hi
  simpa only [real_inner_comm v] using he.symm

theorem guard_work {q : H} (hq : q ∈ Good L b.region) (v : H) :
    ⟪guardForce L b q,v⟫ = ∫ x, guardSlope (vol L q x) *
      contract (cofactor (matrix L q x)) (spatial (displ L v) x) ∂b.vol := by
  simp only [integrated_guardReaction L b hq,guardReaction_work]

/-- A closed time neighborhood and the compact material region jointly bound
the power density, giving domination even as the constitutive law is singular. -/
theorem guard_rate {q v : ℝ → H} {t : ℝ}
    (h : ∀ᶠ s in 𝓝 t, q s ∈ Good L b.region ∧ HasDerivAt q (v s) s ∧ ContinuousAt v s) :
    HasDerivAt (fun s => guard L b (q s)) ⟪guardForce L b (q t),v t⟫ t := by
  rw [integrated_guardReaction L b h.self_of_nhds.1]
  obtain ⟨r,hr,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  let F := fun s x => (vol L (q s) x - 1)^4 / (vol L (q s) x)^3
  let D := fun s x => ⟪guardReaction L (q s) x,v s⟫
  have hd (z : ℝ × Vec) (hz : z ∈ closedBall t r ×ˢ b.region) :
      ContinuousAt (Function.uncurry D) z := by
    obtain ⟨hg,hq,hv⟩ := he hz.1
    have hc : ContinuousAt (fun w : ℝ × Vec => (q w.1,w.2)) z :=
      (hq.continuousAt.comp continuous_fst.continuousAt).prodMk_nhds continuous_snd.continuousAt
    exact ((smooth_guardReaction L (z := (q z.1,z.2)) (hg _ hz.2)).continuousAt.comp
      (f := fun w : ℝ × Vec => (q w.1,w.2)) hc).inner
      (hv.comp continuous_fst.continuousAt)
  have hi : Integrable (D t) b.vol := by
    apply ContinuousOn.integrableOn_compact b.compact
    intro x hx
    exact ((hd (t,x) ⟨mem_closedBall_self hr.le,hx⟩).comp
      (show ContinuousAt (fun z => (t,z)) x from
        (continuous_const.prodMk continuous_id).continuousAt)).continuousWithinAt
  obtain ⟨M,hM⟩ := ((isCompact_closedBall t r).prod b.compact).exists_bound_of_continuousOn
    (f := Function.uncurry D) (fun z hz => (hd z hz).continuousWithinAt)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (x₀ := t) hr (h.mono fun _ hh => (guard_integrable L b hh.1).aestronglyMeasurable)
    (guard_integrable L b h.self_of_nhds.1) hi.aestronglyMeasurable ?_ (integrable_const M) ?_).2
  · exact b.vol_inside.mono fun x hx s hsr => hM (s,x) ⟨ball_subset_closedBall hsr,hx⟩
  · refine b.vol_inside.mono fun x hx s hsr => ?_
    obtain ⟨hg,hq,_⟩ := he (ball_subset_closedBall hsr)
    exact guard_density_rate L hq (hg x hx)

end Kasumi.FreeBoundary.Medium.Global
end
#print axioms Kasumi.FreeBoundary.Medium.Global.guard_nonneg
#print axioms Kasumi.FreeBoundary.Medium.Global.guardSlope_rate
#print axioms Kasumi.FreeBoundary.Medium.Global.guardReaction_work
#print axioms Kasumi.FreeBoundary.Medium.Global.guard_density_rate
#print axioms Kasumi.FreeBoundary.Medium.Global.smooth_guard_density
#print axioms Kasumi.FreeBoundary.Medium.Global.smooth_guardReaction
#print axioms Kasumi.FreeBoundary.Medium.Global.guard_lip
#print axioms Kasumi.FreeBoundary.Medium.Global.guard_integrable
#print axioms Kasumi.FreeBoundary.Medium.Global.guardForce_lip
#print axioms Kasumi.FreeBoundary.Medium.Global.integrated_guardReaction
#print axioms Kasumi.FreeBoundary.Medium.Global.guard_work
#print axioms Kasumi.FreeBoundary.Medium.Global.guard_rate
