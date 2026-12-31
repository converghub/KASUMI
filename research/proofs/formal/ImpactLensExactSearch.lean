import ImpactLensExactPath
import ImpactLensExactNecessity

/-! The explicit dyadic search is eventually feasible at every width above the threshold, and no finite rational trial can attain it at equality. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface


open scoped Topology

theorem eventually_legal : ∀ᶠ n in atTop, legal (trial n) := by
  have h : Tendsto (fun n => ((trial n).h : ℝ)) atTop (𝓝 0) := width_limit
  have k := h.div_const 2
  have o := tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ))
  have left₀ := (lower_limit.sub k).eventually_const_lt
    (show 0 < cutLow-0/2 by simpa using cut_intervals.1.1)
  have left₁ := (lower_limit.add k).eventually_lt ((o.sub k).sub k)
    (by simpa using cut_intervals.1.2)
  have right₀ := ((o.add k).add k).eventually_lt (upper_limit.sub k)
    (by simpa using cut_intervals.2.1)
  have right₁ := (upper_limit.add k).eventually_lt_const
    (show cutHigh+0/2 < 2 by simpa using cut_intervals.2.2)
  have hd := (continuous_det.continuousAt.tendsto.comp converge).eventually_ne unobstructed
  filter_upwards [left₀,left₁,right₀,right₁,hd] with n h₁ h₂ h₃ h₄ h₅
  refine ⟨width_pos _,?_,?_,?_,?_,?_⟩
  · apply Rat.cast_le (K:=ℝ) |>.mp
    simpa using h₁.le
  · apply Rat.cast_le (K:=ℝ) |>.mp
    simpa using h₂.le
  · apply Rat.cast_le (K:=ℝ) |>.mp
    simpa using h₃.le
  · apply Rat.cast_le (K:=ℝ) |>.mp
    simpa using h₄.le
  intro he
  apply h₅
  change determinant (atPoints (atTrial n)) = 0
  rw [param,←cast_determinant,he,Rat.cast_zero]

theorem width_criterion (p : ℝ) :
    (∃ t, legal t ∧ (clearance t : ℝ) ≤ p) ↔ 2/contrast-2 < p := by
  constructor
  · rintro ⟨t,ht,hu⟩
    exact (strict_limit ht).trans_le hu
  intro h
  obtain ⟨n,hl,hk⟩ := (eventually_legal.and (gap_limit.eventually_lt_const h)).exists
  exact ⟨trial n,hl,hk.le⟩

theorem search_limit (p : ℝ) (hp : 2/contrast-2 < p) :
    ∀ᶠ n in atTop, legal (trial n) ∧ (clearance (trial n) : ℝ) < p :=
  eventually_legal.and (gap_limit.eventually_lt_const hp)

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.eventually_legal
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.width_criterion
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.search_limit
