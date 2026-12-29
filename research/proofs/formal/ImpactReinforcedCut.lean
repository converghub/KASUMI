import ImpactReinforcedSmooth

/-! A smooth scalar truncation preserves the germ at zero and rejects
levels above twice its scale. Its slope bound does not depend on that
scale. Applied to a nonnegative material, its entire first jet can be
made uniformly small on any prescribed compact set. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open scoped ContDiff

def cutFunction (x : ℝ) := x * (1 - ramp x)
def pulse (δ x : ℝ) := δ * cutFunction (x / δ)

theorem cut_smooth : ContDiff ℝ ∞ cutFunction :=
  contDiff_id.mul (contDiff_const.sub
    ((Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_id.sub contDiff_const)))

theorem cut_tail {x : ℝ} (hx : 2 ≤ x) : cutFunction x = 0 := by
  rw [cutFunction,ramp_on hx,sub_self,mul_zero]

theorem slope_bound : ∃ K : ℝ, 0 < K ∧ ∀ x ≥ 0, |deriv cutFunction x| ≤ K := by
  obtain ⟨C,h⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2)).exists_bound_of_continuousOn
    (cut_smooth.continuous_deriv (by simp)).continuousOn
  refine ⟨max 1 C,lt_of_lt_of_le one_pos (le_max_left _ _),fun x hx => ?_⟩
  rcases le_or_gt x 2 with h₂|h₂
  · rw [←Real.norm_eq_abs]
    exact (h x ⟨hx,h₂⟩).trans (le_max_right _ _)
  have he : cutFunction =ᶠ[𝓝 x] fun _ => 0 :=
    (lt_mem_nhds h₂ : ∀ᶠ t in 𝓝 x, 2 < t).mono fun _ ht => cut_tail ht.le
  rw [he.deriv_eq,deriv_const,abs_zero]
  exact zero_le_one.trans (le_max_left _ _)

theorem pulse_smooth (δ : ℝ) : ContDiff ℝ ∞ (pulse δ) :=
  contDiff_const.mul (cut_smooth.comp (contDiff_id.div_const δ))

variable {δ x : ℝ}

theorem pulse_deriv (hd : 0 < δ) (x : ℝ) : deriv (pulse δ) x = deriv cutFunction (x/δ) := by
  have h := (cut_smooth.differentiable (by simp) (x/δ)).hasDerivAt
  have hx := (hasDerivAt_id' x).div_const δ
  apply HasDerivAt.deriv
  apply ((h.comp x hx).const_mul δ).congr_deriv
  field_simp

theorem pulse_bound (hd : 0 < δ) (hx : 0 ≤ x) : 0 ≤ pulse δ x ∧ pulse δ x ≤ x := by
  rw [pulse,cutFunction,←mul_assoc,mul_div_cancel₀ _ hd.ne']
  exact ⟨mul_nonneg hx (sub_nonneg.mpr (Real.smoothTransition.le_one _)),
    mul_le_of_le_one_right hx (sub_le_self _ (Real.smoothTransition.nonneg _))⟩

theorem pulse_inner (hd : 0 < δ) (hx : x ≤ δ) : pulse δ x = x := by
  rw [pulse,cutFunction,ramp_off ((div_le_one hd).mpr hx),sub_zero,mul_one,mul_div_cancel₀ _ hd.ne']

theorem pulse_outer (hd : 0 < δ) (hx : 2*δ ≤ x) : pulse δ x = 0 := by
  rw [pulse,cut_tail ((le_div_iff₀ hd).mpr hx),mul_zero]

def cut (δ : ℝ) := compose (pulse δ) ((pulse_smooth δ).differentiable (by simp))

variable {A : Material}

theorem cut_physical (hA : Physical A) (hd : 0 < δ) : Physical (cut δ A) :=
  physical_compose (pulse_smooth δ) (fun _ hx => (pulse_bound hd hx).1) hA

theorem cut_inner (hA : Physical A) (hd : 0 < δ) {X : Mat} (hx : A.W X = 0) :
    (cut δ A).W =ᶠ[𝓝 X] A.W := by
  have he : A.W X < δ := hx.trans_lt hd
  filter_upwards [hA.smooth.continuous.continuousAt.eventually (gt_mem_nhds he)] with Y hy
  exact pulse_inner hd hy.le

theorem cut_outer (hA : Physical A) (hd : 0 < δ) {X : Mat} (hx : 2*δ < A.W X) :
    (cut δ A).W =ᶠ[𝓝 X] fun _ => 0 := by
  filter_upwards [hA.smooth.continuous.continuousAt.eventually (lt_mem_nhds hx)] with Y hy
  exact pulse_outer hd hy.le

theorem cut_value (hA : Physical A) (hd : 0 < δ) (X : Mat) : (cut δ A).W X ≤ 2*δ := by
  rcases le_total (A.W X) (2*δ) with h|h
  · exact (pulse_bound hd (hA.nonneg X)).2.trans h
  exact (pulse_outer hd h).trans_le (by positivity)

theorem cut_piola (hd : 0 < δ) (X : Mat) :
    (cut δ A).P X = deriv cutFunction (A.W X / δ) • A.P X := by
  change deriv (pulse δ) (A.W X) • A.P X = _
  rw [pulse_deriv hd]

theorem cut_small (hA : Physical A) {K : Set Mat} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s > 0, ∀ d : ℝ, 0 < d → d < s → ∀ X ∈ K,
      (cut d A).W X < ε ∧ ‖(cut d A).P X‖ < ε := by
  obtain ⟨L,hL,hc⟩ := slope_bound
  have hbad := hK.inter_right (isClosed_le (continuous_const (y := ε / L))
    (piola_smooth hA.smooth).continuous.norm)
  have hp : ∀ X ∈ K ∩ {X | ε / L ≤ ‖A.P X‖}, 0 < A.W X := by
    intro X hx
    rcases (hA.nonneg X).eq_or_lt with he|he
    · have h : ε / L ≤ ‖A.P X‖ := hx.2
      rw [piola_vanishes hA.smooth hA.nonneg he.symm,norm_zero] at h
      exact False.elim ((div_pos hε hL).not_le h)
    exact he
  obtain ⟨b,hb,hmin⟩ := hbad.exists_forall_le' hA.smooth.continuous.continuousOn hp
  refine ⟨min ε b / 2,by positivity,fun d hd hu X hx => ?_⟩
  have ha : 2*d < min ε b := by linarith only [hu]
  refine ⟨(cut_value hA hd X).trans_lt (ha.trans_le (min_le_left _ _)),?_⟩
  by_cases hh : ε / L ≤ ‖A.P X‖
  · have hz : 2*d < A.W X := ha.trans_le ((min_le_right _ _).trans (hmin X ⟨hx,hh⟩))
    have he : (cut d A).W X = 0 := pulse_outer hd hz.le
    have hf := cut_physical hA hd
    rw [piola_vanishes hf.smooth hf.nonneg he,norm_zero]
    exact hε
  rw [cut_piola hd,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (hc _ (div_nonneg (hA.nonneg X) hd.le)) (norm_nonneg _)).trans_lt
    ((lt_div_iff₀' hL).mp (not_le.mp hh))

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.cut_smooth
#print axioms Kasumi.Impact.Atlas.Reinforced.cut_tail
#print axioms Kasumi.Impact.Atlas.Reinforced.slope_bound
#print axioms Kasumi.Impact.Atlas.Reinforced.pulse_smooth
#print axioms Kasumi.Impact.Atlas.Reinforced.pulse_deriv
#print axioms Kasumi.Impact.Atlas.Reinforced.pulse_bound
#print axioms Kasumi.Impact.Atlas.Reinforced.pulse_inner
#print axioms Kasumi.Impact.Atlas.Reinforced.pulse_outer
#print axioms Kasumi.Impact.Atlas.Reinforced.cut_physical
#print axioms Kasumi.Impact.Atlas.Reinforced.cut_inner
#print axioms Kasumi.Impact.Atlas.Reinforced.cut_outer
#print axioms Kasumi.Impact.Atlas.Reinforced.cut_value
#print axioms Kasumi.Impact.Atlas.Reinforced.cut_piola
#print axioms Kasumi.Impact.Atlas.Reinforced.cut_small
