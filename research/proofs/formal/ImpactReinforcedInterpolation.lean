import ImpactReinforcedPulse

/-! Prescribe the pure volume curvature independently at finitely many
volumes with one smooth correction. The same correction works for every
stream, entropy, label and caloric chart using this calibration set. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open scoped ContDiff

def AtVolume (f : ℝ → ℝ) (x w : ℝ) := f =ᶠ[𝓝 x] fun t => w * centered x t

structure Small (f : ℝ → ℝ) (ε : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  close : ∀ x, |f x| + |deriv f x| < ε

variable {V U : Set ℝ} {ε : ℝ}

def Accumulates (V : Set ℝ) (a : ℝ) := a ∈ _root_.closure (V \ {a})

theorem not_accumulating (hV : V.Finite) (a : ℝ) : ¬ Accumulates V a := by
  rw [Accumulates,(hV.diff (t := {a})).isClosed.closure_eq]
  exact fun h => h.2 rfl

theorem add_finite (hU : U.Finite) (a : ℝ) : Accumulates (V ∪ U) a ↔ Accumulates V a := by
  rw [Accumulates,union_diff_distrib,closure_union,mem_union]
  exact or_iff_left (not_accumulating hU a)

theorem volume_adjustment (a w : ℝ) (hε : 0 < ε) (hp : Accumulates V a → w = 0) :
    ∃ f, Small f ε ∧ AtVolume f a w ∧ ∀ x ∈ V, x ≠ a → f =ᶠ[𝓝 x] fun _ => 0 := by
  by_cases hn : Accumulates V a
  · rw [hp hn]
    refine ⟨fun _ => 0,⟨contDiff_const,?_⟩,Eventually.of_forall (fun _ => (zero_mul _).symm),
      fun _ _ _ => EventuallyEq.rfl⟩
    intro x
    simpa only [deriv_const,abs_zero,add_zero] using hε
  rw [Accumulates,Metric.mem_closure_iff] at hn
  push_neg at hn
  obtain ⟨d,hd,hs⟩ := hn
  obtain ⟨L,hL,hc⟩ := slope_bound
  let M := (|w|+1)*(1+L)
  have hm : 0 < M := by unfold M; positivity
  obtain ⟨R,hr,h⟩ := exists_between (lt_min one_pos (lt_min hd (div_pos hε hm)))
  obtain ⟨hu,hg,he⟩ := (show R < 1 ∧ R < d ∧ R < ε / M by simpa only [lt_min_iff] using h)
  refine ⟨adjust a w (R^2/4),⟨adjust_smooth _ _ _,fun x =>
    (adjusted_bound a w x hr hu.le hL hc).trans_lt ((lt_div_iff₀' hm).mp he)⟩,
    adjusted_near _ _ (by positivity),fun x hx hn => adjusted_off _ (by positivity) ?_⟩
  have h₀ := hg.trans_le (hs x ⟨hx,hn⟩)
  rw [dist_comm,Real.dist_eq] at h₀
  have h₁ : R^2 < (x-a)^2 := sq_lt_sq.mpr (by rw [abs_of_pos hr]; exact h₀)
  unfold centered
  linarith only [h₁]

theorem small_sum {f g : ℝ → ℝ} (hf : Small f (ε/2)) (hg : Small g (ε/2)) :
    Small (fun x => f x + g x) ε := by
  refine ⟨hf.smooth.add hg.smooth,fun x => ?_⟩
  rw [deriv_add (hf.smooth.differentiable (by simp) x) (hg.smooth.differentiable (by simp) x)]
  linarith only [abs_add_le (f x) (g x),abs_add_le (deriv f x) (deriv g x),hf.close x,hg.close x]

theorem interpolate_when (hU : U.Finite) (W : ℝ → ℝ) (hε : 0 < ε)
    (hp : ∀ a ∈ U, Accumulates V a → W a = 0) :
    ∃ f, Small f ε ∧ (∀ x ∈ U, AtVolume f x (W x)) ∧
      ∀ x ∈ V, x ∉ U → f =ᶠ[𝓝 x] fun _ => 0 := by
  induction U,hU using Set.Finite.induction_on generalizing V ε with
  | empty =>
    refine ⟨fun _ => 0,⟨contDiff_const,?_⟩,fun _ hx => False.elim hx,fun _ _ _ => EventuallyEq.rfl⟩
    intro x
    simpa only [deriv_const,abs_zero,add_zero] using hε
  | @insert a T ha ht ih =>
    obtain ⟨f,hf,h₁,h₂⟩ := volume_adjustment (V := V ∪ T) a (W a) (half_pos hε)
      (fun h => hp _ (mem_insert _ _) ((add_finite ht a).mp h))
    have he : ∀ b ∈ T, Accumulates (insert a V) b → W b = 0 := by
      intro b hb
      rw [Set.insert_eq,union_comm,add_finite (finite_singleton a)]
      exact hp b (mem_insert_of_mem _ hb)
    obtain ⟨g,hg,h₃,h₄⟩ := ih (half_pos hε) he
    refine ⟨fun x => f x + g x,small_sum hf hg,?_,?_⟩
    · intro x hx
      rcases hx with rfl|hx
      · filter_upwards [h₁,h₄ x (mem_insert _ _) ha] with t he hz
        rw [he,hz,add_zero]
      have hn : x ≠ a := by rintro rfl; exact ha hx
      filter_upwards [h₂ x (.inr hx) hn,h₃ x hx] with t hz he
      rw [hz,he,zero_add]
    intro x hx hn
    have hne : x ≠ a := fun he => hn (.inl he)
    filter_upwards [h₂ x (.inl hx) hne,h₄ x (mem_insert_of_mem _ hx)
      (fun h => hn (.inr h))] with t h₅ h₆
    rw [h₅,h₆,add_zero]

theorem interpolate_on (hV : V.Finite) (hU : U.Finite) (W : ℝ → ℝ) (hε : 0 < ε) :
    ∃ f, Small f ε ∧ (∀ x ∈ U, AtVolume f x (W x)) ∧
      ∀ x ∈ V, x ∉ U → f =ᶠ[𝓝 x] fun _ => 0 :=
  interpolate_when hU W hε (fun a _ h => False.elim (not_accumulating hV a h))

theorem interpolate (hV : V.Finite) (W : ℝ → ℝ) (hε : 0 < ε) :
    ∃ f, Small f ε ∧ ∀ x ∈ V, AtVolume f x (W x) := by
  obtain ⟨f,h,h₀,_⟩ := interpolate_on hV hV W hε
  exact ⟨f,h,h₀⟩

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.not_accumulating
#print axioms Kasumi.Impact.Atlas.Reinforced.add_finite
#print axioms Kasumi.Impact.Atlas.Reinforced.volume_adjustment
#print axioms Kasumi.Impact.Atlas.Reinforced.small_sum
#print axioms Kasumi.Impact.Atlas.Reinforced.interpolate_when
#print axioms Kasumi.Impact.Atlas.Reinforced.interpolate_on
#print axioms Kasumi.Impact.Atlas.Reinforced.interpolate
