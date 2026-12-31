import GeneralAllowance
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! Compactness of tested channel values. Countably many windows share
one subsequence, even when the underlying meshes change at each step. -/
noncomputable section
namespace Kasumi.General.Limit
open Filter Finset
open scoped Topology

variable {Ω : Type*} [Countable Ω]
abbrev Samples (Ω : Type*) := Ω → Fin 5 → ℝ

def Valid (b : Ω → ℝ) (a : Samples Ω) :=
  (∀ w i, 0 ≤ a w i) ∧ ∀ w, ∑ i, a w i = b w

theorem extract {u : ℕ → Samples Ω} {b : Ω → ℝ}
    (hn : ∀ n w i, 0 ≤ u n w i)
    (hc : ∀ w, Tendsto (fun n => ∑ i, u n w i) atTop (𝓝 (b w))) :
    ∃ a : Samples Ω, Valid b a ∧ ∃ s : ℕ → ℕ, StrictMono s ∧
      Tendsto (u ∘ s) atTop (𝓝 a) := by
  have ub (w : Ω) : ∃ M : ℝ, ∀ n, ∑ i, u n w i ≤ M := by
    obtain ⟨m,hm⟩ := (hc w).bddAbove_range
    exact ⟨m, fun n => hm ⟨n,rfl⟩⟩
  choose M hm using ub
  let top : Samples Ω := fun w _ => M w
  have hi (n : ℕ) : u n ∈ Set.Icc (0 : Samples Ω) top :=
    ⟨fun w i => hn n w i, fun w i =>
      (single_le_sum (f := u n w) (fun j _ => hn n w j) (mem_univ i)).trans (hm w n)⟩
  obtain ⟨a,ha,s,hs,lim⟩ := isCompact_Icc.tendsto_subseq hi
  refine ⟨a, ⟨fun w i => ha.1 w i, fun w => ?_⟩, s, hs, lim⟩
  have h : Tendsto (fun n => ∑ i, u (s n) w i) atTop (𝓝 (∑ i, a w i)) :=
    tendsto_finset_sum univ fun i _ => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp lim w) i
  exact tendsto_nhds_unique h ((hc w).comp hs.tendsto_atTop)

/-- A separating limit report promotes subsequential balance to convergence
of every tested heat. Continuity is required only of the report functional. -/
theorem identify {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {u : ℕ → Samples Ω} {b : Ω → ℝ} {z : Z} {f : Samples Ω → Z}
    (hn : ∀ n w i, 0 ≤ u n w i)
    (hc : ∀ w, Tendsto (fun n => ∑ i, u n w i) atTop (𝓝 (b w)))
    (hf : Continuous f) (hz : Tendsto (f ∘ u) atTop (𝓝 z))
    (uniq : ∀ a a', Valid b a → Valid b a' → f a = z → f a' = z → a = a') :
    ∃ a, Valid b a ∧ f a = z ∧ Tendsto u atTop (𝓝 a) := by
  obtain ⟨a,ha,s,hs,lim⟩ := extract hn hc
  have he : f a = z := tendsto_nhds_unique ((hf.tendsto a).comp lim)
    (hz.comp hs.tendsto_atTop)
  refine ⟨a,ha,he,tendsto_of_subseq_tendsto ?_⟩
  intro j hj
  obtain ⟨v,hv,k,hk,lk⟩ := extract (u := u ∘ j) (b := b) (fun n => hn (j n))
    (fun w => (hc w).comp hj)
  have ke : f v = z := tendsto_nhds_unique ((hf.tendsto v).comp lk)
    ((hz.comp hj).comp hk.tendsto_atTop)
  rw [uniq v a hv ha ke he] at lk
  exact ⟨k, lk⟩

end Kasumi.General.Limit
#print axioms Kasumi.General.Limit.extract
#print axioms Kasumi.General.Limit.identify
