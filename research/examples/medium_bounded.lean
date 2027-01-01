import medium_system

/-! Uniform force and ledger bounds on speed balls. Compactness is used only
for material labels paired with a bounded scalar observation. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding reversible
open MeasureTheory Material.Sweep
open scoped RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace Port

theorem observation_bound (p : Port H) (R : ℝ) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : Vec → ℝ → E)
    (hc : Continuous (Function.uncurry f)) :
    ∃ C : ℝ, ∀ v : H, ‖v‖ ≤ R → ‖∫ x, f x ⟪p.probe x,v⟫ ∂p.μ‖ ≤ C := by
  letI := p.finite
  obtain ⟨A,hA⟩ := p.compact.exists_bound_of_continuousOn p.smooth.continuous.continuousOn
  obtain ⟨B,hB⟩ := (p.compact.prod (isCompact_closedBall (0 : ℝ) (A * R)))
    |>.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨B * p.μ.real Set.univ, fun v hv => norm_integral_le_of_norm_le_const ?_⟩
  apply p.inside.mono
  intro x hx
  apply hB (x,⟪p.probe x,v⟫) ⟨hx,?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (hA x hx) hv (norm_nonneg _) ((norm_nonneg _).trans (hA x hx)))

variable [CompleteSpace H]

theorem inlet_bounds (p : Port H) (R : ℝ) :
    ∃ A B : ℝ, ∀ v : H, ‖v‖ ≤ R →
      ‖p.load v‖ ≤ A ∧ ‖p.shock v‖ ≤ B ∧ ‖p.rev v‖ ≤ B ∧ ‖p.input v‖ ≤ B := by
  have hu : Continuous (fun y : Vec × ℝ => p.wind y.1 - y.2) :=
    (p.regular.continuous.comp continuous_fst).sub continuous_snd
  have hp := Reaction.push_continuous.comp hu
  have hs : Continuous (fun y : Vec × ℝ => Reaction.heat (p.wind y.1 - y.2)) := by
    apply Continuous.comp (g := Reaction.heat) _ hu
    exact continuous_iff_continuousAt.mpr fun x =>
      (Port.shock_local (f := id) (z := x) (smooth_lip contDiffAt_id)).at_continuous
  have hr : Continuous (fun y : Vec × ℝ => reversible (p.wind y.1 - y.2)) := by
    apply Continuous.comp (g := reversible) _ hu
    exact continuous_iff_continuousAt.mpr fun x =>
      (Port.rev_local (f := id) (z := x) (smooth_lip contDiffAt_id)).at_continuous
  have hi : Continuous (fun y : Vec × ℝ => supply (p.wind y.1) y.2) := by
    simp_rw [← power_split]
    exact ((hp.mul continuous_snd).add hr).add hs
  obtain ⟨A,hA⟩ := p.observation_bound R (fun x w => Reaction.push (p.wind x - w) • p.probe x)
    (hp.smul (p.smooth.continuous.comp continuous_fst))
  obtain ⟨B,hB⟩ := p.observation_bound R (fun x w => Reaction.heat (p.wind x - w)) hs
  obtain ⟨C,hC⟩ := p.observation_bound R (fun x w => reversible (p.wind x - w)) hr
  obtain ⟨D,hD⟩ := p.observation_bound R (fun x w => supply (p.wind x) w) hi
  exact ⟨A, max B (max C D), fun v hv =>
    ⟨hA v hv, (hB v hv).trans (le_max_left ..),
      (hC v hv).trans ((le_max_left ..).trans (le_max_right ..)),
      (hD v hv).trans ((le_max_right ..).trans (le_max_right ..))⟩⟩

theorem drag_bounds (p : Port H) (R : ℝ) :
    ∃ A : ℝ, ∀ v : H, ‖v‖ ≤ R → ‖p.drag v‖ ≤ A ∧ ‖p.loss v‖ ≤ A := by
  obtain ⟨A,hA⟩ := p.observation_bound R (fun x w => w • p.probe x)
    (continuous_snd.smul (p.smooth.continuous.comp continuous_fst))
  obtain ⟨B,hB⟩ := p.observation_bound R (fun _ w => w^2) (continuous_snd.pow 2)
  exact ⟨max A B, fun v hv =>
    ⟨(hA v hv).trans (le_max_left ..), (hB v hv).trans (le_max_right ..)⟩⟩

end Port

variable [CompleteSpace H]

/-- The histories of reversible compression and work need no a priori bound.
Only the upper bound on accumulated heat enters the feedback factor. -/
theorem ports_bounded (S : System H) (R : ℝ) :
    ∃ C : ℝ, ∀ (v : H) (z : Book), ‖v‖ ≤ R → heat z ≤ R →
      ‖applied S v z‖ ≤ C ∧ ‖changes S v z‖ ≤ C := by
  obtain ⟨A,B,hI⟩ := S.inlet.inlet_bounds R
  choose D hD using fun i => (S.ports i).drag_bounds R
  let M := 1 + S.gain * max R 0
  refine ⟨max (A + M * ∑ i, D i) (max (M * ‖D‖) B), ?_⟩
  intro v z hv hz
  obtain ⟨hl,hs,hr,hi⟩ := hI v hv
  have hf : ‖factor S z‖ ≤ M := by
    rw [Real.norm_eq_abs, abs_of_pos (factor_positive S z)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (max_le_max hz le_rfl) S.gain_nonneg)
  have hm := (norm_nonneg _).trans hf
  constructor
  · apply le_trans _ (le_max_left ..)
    unfold applied
    apply (norm_sub_le ..).trans
    rw [norm_smul]
    exact add_le_add hl (mul_le_mul hf
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (hD i v hv).1))
      (norm_nonneg _) hm)
  · apply le_trans _ (le_max_right ..)
    simp only [changes, norm_prod_le_iff]
    refine ⟨?_, hs.trans (le_max_right ..), hr.trans (le_max_right ..),
      hi.trans (le_max_right ..)⟩
    apply le_trans _ (le_max_left ..)
    apply (pi_norm_le_iff_of_nonempty _).mpr
    intro i
    rw [norm_mul]
    exact mul_le_mul hf ((hD i v hv).2.trans
      ((le_abs_self _).trans (norm_le_pi_norm D i))) (norm_nonneg _) hm

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.Port.observation_bound
#print axioms Kasumi.FreeBoundary.Medium.Port.inlet_bounds
#print axioms Kasumi.FreeBoundary.Medium.Port.drag_bounds
#print axioms Kasumi.FreeBoundary.Medium.ports_bounded
