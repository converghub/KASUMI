import ImpactAtlasWeak
import ImpactAtlasSide

/-! One-sided integration by parts. The old source is kept strictly inside
the open side even if it charges the cutting surface. -/
noncomputable section
namespace Kasumi.Impact.Atlas
open Coupled MeasureTheory Set Filter
open scoped Topology

variable (g : Graph) (s : ℝ) (C : Current) {φ : Scalar}

theorem cut_work (hp : Test φ) (n : ℕ) (x : X) :
    Wedge.work (cut g s n * φ) C x =
      cut g s n x * Wedge.work φ C x +
        s * (kernel g s n x * (Wedge.work (level g) C x * φ x)) := by
  have h (k : Slot) : dx k (cut g s n * φ) x =
      cut g s n x * dx k φ x + φ x * (s * kernel g s n x * dx k (level g) x) := by
    rw [←cut_deriv]
    exact Chart.product ((cut_smooth g s n).differentiable le_rfl x)
      (hp.smooth.differentiable le_rfl x) k
  simp only [Wedge.work,h,Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem cut_active (hp : Test φ) (hc : ∀ k, Nice (C k)) (n : ℕ) :
    Integrable (fun x => cut g s n x * Wedge.work φ C x) volume := by
  have hi := work_integrable hc hp
  refine hi.norm.mono' ((cut_smooth g s n).continuous.aestronglyMeasurable.mul
    hi.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (cut_range g s n x)

theorem cut_bulk (hp : Test φ) (hc : ∀ k, Nice (C k)) :
    Tendsto (fun n => ∫ x, cut g s n x * Wedge.work φ C x) atTop
      (𝓝 (∫ x, (side g s).indicator (Wedge.work φ C) x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖Wedge.work φ C x‖)
    (fun n => (cut_active g s C hp hc n).aestronglyMeasurable)
    (work_integrable hc hp).norm (fun n => Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => ?_)
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (cut_range g s n x)
  simpa only [indicator_apply] using cut_limit g s x (Wedge.work φ C x)

theorem work_trace {f : Scalar} {T : Vec → ℝ} (hp : Test φ) (ht : Trace g s f T) :
    Trace g s (fun x => f x * φ x) (fun y => T y * φ (face g y)) := by
  filter_upwards [ht] with y hy
  exact hy.mul ((hp.smooth.continuous.tendsto _).comp (step g s y))

theorem restricted {S : Source} {T : Vec → ℝ} (hs : Sign s)
    (hw : Weak C S) (ht : Trace g s (Wedge.work (level g) C) T) (hp : Test φ) :
    (∫ x, (side g s).indicator (Wedge.work φ C) x) +
      s * area g T φ + S ((side g s).indicator φ) = 0 := by
  let f := fun x => Wedge.work (level g) C x * φ x
  have hf : Nice f := (nice_sum (f := fun k x => C k x * dx k (level g) x)
    (fun k => (hw.coeff k).mul (nice (normal_cont g k)))).mul (nice hp.smooth.continuous)
  have hc : HasCompactSupport f := hp.cpt.mul_left
  have h₁ := cut_bulk g s C hp hw.coeff
  have h₂ := (concentration g s f hs hf hc (work_trace g s hp ht)).const_mul s
  have h₃ := hw.source g s φ (nice hp.smooth.continuous) hp.cpt
  refine tendsto_nhds_unique ((h₁.add h₂).add h₃) (tendsto_const_nhds.congr' ?_)
  refine Eventually.of_forall fun n => ?_
  have hx := hw.equation (cut g s n * φ)
    ⟨(cut_smooth g s n).mul hp.smooth,hp.cpt.mul_left⟩
  have hi : Integrable (fun x => kernel g s n x * f x) volume :=
    ((nice (kernel_cont g s n)).mul hf).integrable hc.mul_left
  simp_rw [cut_work g s C hp] at hx
  rw [integral_add (cut_active g s C hp hw.coeff n) (hi.const_mul s),
    integral_const_mul] at hx
  exact hx.symm

end Kasumi.Impact.Atlas
#print axioms Kasumi.Impact.Atlas.cut_work
#print axioms Kasumi.Impact.Atlas.cut_active
#print axioms Kasumi.Impact.Atlas.cut_bulk
#print axioms Kasumi.Impact.Atlas.work_trace
#print axioms Kasumi.Impact.Atlas.restricted
