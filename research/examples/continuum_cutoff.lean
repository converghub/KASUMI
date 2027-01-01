import exchange
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! A nonnegative common multiplier leaves the exchange law unchanged
throughout the requested state range. The truncated vector field has
one state Lipschitz bound valid at every space-time point. -/
noncomputable section
namespace Kasumi.Continuum.Chamber
open Coupled General General.Thermal Exchange Metric
open scoped NNReal

theorem box_norm {x : X} (hx : x ∈ box) : ‖x‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [Real.norm_eq_abs]
  cases i using Fin.cases
  · rw [abs_of_nonneg hx.1]
    exact hx.2.1
  · exact hx.2.2 _

theorem compact_box : IsCompact box := by
  apply (isCompact_closedBall (0 : X) 1).of_isClosed_subset box_closed
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  exact box_norm hx

theorem compact_multiplier {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E → V} (hf : ContDiff ℝ 1 f) (R : ℝ) :
    ∃ (g : E → V) (K : ℝ≥0), ContDiff ℝ 1 g ∧ LipschitzWith K g ∧
      (∀ z, ∃ a : ℝ, 0 ≤ a ∧ g z = a • f z) ∧
      (∀ z, ‖z‖ ≤ R → g z = f z) := by
  let b : ContDiffBump (0 : E) :=
    ⟨max 1 R, max 1 R + 1, one_pos.trans_le (le_max_left _ _), lt_add_one _⟩
  let g : E → V := fun z => b z • f z
  have hg : ContDiff ℝ 1 g := (b.contDiff (n := 1)).smul hf
  have hs : HasCompactSupport g := b.hasCompactSupport.smul_right (f' := f)
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hg le_rfl
  refine ⟨g,K,hg,hK,fun z => ⟨_,b.nonneg' z,rfl⟩,?_⟩
  intro z hz
  have h : z ∈ closedBall (0 : E) b.rIn := by
    rw [mem_closedBall,dist_zero_right]
    exact hz.trans (le_max_right _ _)
  exact (congrArg (fun a : ℝ => a • f z) (b.one_of_mem_closedBall h)).trans (one_smul ℝ _)

theorem truncate_law {F : Law} (hf : ContDiff ℝ 1 (fun z : X × Vec => F z.1 z.2)) (R : ℝ) :
    ∃ (G : Law) (K : ℝ≥0), ContDiff ℝ 1 (fun z : X × Vec => G z.1 z.2) ∧
      (∀ x, LipschitzWith K (G x)) ∧
      (∀ x v, ∃ a : ℝ, 0 ≤ a ∧ G x v = a • F x v) ∧
      (∀ x ∈ box, ∀ v : Vec, ‖v‖ ≤ R → G x v = F x v) := by
  obtain ⟨g,K,hg,hK,hs,he⟩ := compact_multiplier hf (max 1 R)
  refine ⟨fun x v => g (x,v),K,hg,?_,fun x v => hs (x,v),?_⟩
  · intro x
    apply LipschitzWith.of_dist_le_mul
    intro v w
    simpa only [Prod.dist_eq,dist_self,max_eq_right dist_nonneg] using
      hK.dist_le_mul (x,v) (x,w)
  intro x hx v hv
  exact he (x,v) (max_le_max (box_norm hx) hv)

end Kasumi.Continuum.Chamber
end

#print axioms Kasumi.Continuum.Chamber.box_norm
#print axioms Kasumi.Continuum.Chamber.compact_box
#print axioms Kasumi.Continuum.Chamber.compact_multiplier
#print axioms Kasumi.Continuum.Chamber.truncate_law
