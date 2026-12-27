import PressureWorkSharpPeak

/-! Completeness for strict peak signs and an exact characterization of perpetual indecision. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {F : ℝ → ℝ} {o : ℝ → Cut} {s : Search}
  (he : Envelope F o) (ok : Guarded F o s)

variable (zeroGap : ∀ t ∈ Domain, (o t).defect=0)

theorem slope_nonneg (o : ℝ → Cut) : 0 ≤ steepest o :=
  (abs_nonneg _).trans (le_max_left ..)

include he zeroGap

theorem peak_continuous : ContinuousOn F Domain := by
  apply LipschitzOnWith.continuousOn (K:=(steepest o).toNNReal)
  apply LipschitzOnWith.of_le_add_mul
  intro x hx y hy
  rw [Real.coe_toNNReal _ (slope_nonneg _),Real.dist_eq]
  refine (he.upper y hy x hx).trans ?_
  rw [line,←active_line he hy (zeroGap _ hy)]
  apply add_le_add_left
  apply (le_abs_self _).trans
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (rate_bound he zeroGap y hy) (abs_nonneg _)

theorem peak_exists : ∃ y ∈ Domain, ∀ x ∈ Domain, F x ≤ F y := by
  obtain ⟨y,hy,h⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    (peak_continuous he zeroGap)
  exact ⟨y,hy,fun _ hx => h hx⟩

theorem peak_accuracy {e : ℝ} (hp : 0 < e) :
    ∃ n, peakUpper o n-peakLower o n < e := by
  have hm := slope_nonneg o
  have hd : 0 < steepest o+1 := by positivity
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hp hd)
    (show (1/2:ℝ)<1 by norm_num)
  refine ⟨n,(exact_resolution he zeroGap n).trans_lt ?_⟩
  rw [div_pow,one_pow,div_lt_div_iff₀ (by positivity) hd,one_mul] at hn
  rw [pow_succ,div_lt_iff₀ (by positivity)]
  linarith only [hn,hm]

theorem negative_iff :
    (∀ t ∈ Domain, F t < 0) ↔ ∃ n, peakUpper o n < 0 := by
  constructor
  · intro hn
    obtain ⟨t,ht,hm⟩ := peak_exists he zeroGap
    obtain ⟨n,h⟩ := peak_accuracy he zeroGap (neg_pos.mpr (hn t ht))
    obtain ⟨hx,hl,_⟩ := peak_band he n
    exact ⟨n,by linarith only [hl.trans (hm _ hx),h]⟩
  rintro ⟨n,hn⟩ t ht
  exact lt_of_le_of_lt ((peak_band he n).2.2 t ht) hn

theorem positive_iff :
    (∃ t ∈ Domain, 0 < F t) ↔ ∃ n, 0 < peakLower o n := by
  constructor
  · rintro ⟨t,ht,hp⟩
    obtain ⟨n,h⟩ := peak_accuracy he zeroGap hp
    exact ⟨n,by linarith only [h,(peak_band he n).2.2 _ ht]⟩
  rintro ⟨n,hn⟩
  obtain ⟨ht,hl,_⟩ := peak_band he n
  exact ⟨_,ht,hn.trans_le hl⟩

theorem undecided_iff :
    (∀ n, peakLower o n ≤ 0 ∧ 0 ≤ peakUpper o n) ↔
    (∃ t ∈ Domain, F t=0) ∧ ∀ y ∈ Domain, F y ≤ 0 := by
  constructor
  · intro h
    have hu : ∀ y ∈ Domain, F y ≤ 0 := by
      intro y hy
      by_contra! hp
      obtain ⟨n,hn⟩ := (positive_iff he zeroGap).mp ⟨y,hy,hp⟩
      exact (not_le.mpr hn) (h n).1
    have hl : ¬∀ y ∈ Domain, F y < 0 := by
      intro hh
      obtain ⟨n,hn⟩ := (negative_iff he zeroGap).mp hh
      exact (not_le.mpr hn) (h n).2
    push_neg at hl
    obtain ⟨y,hy,hh⟩ := hl
    exact ⟨⟨y,hy,le_antisymm (hu _ hy) hh⟩,hu⟩
  rintro ⟨⟨t,ht,hz⟩,hm⟩ n
  obtain ⟨hb,hl,hu⟩ := peak_band he n
  exact ⟨hl.trans (hm _ hb),hz ▸ hu _ ht⟩

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.slope_nonneg
#print axioms Kasumi.PressureWork.peak_continuous
#print axioms Kasumi.PressureWork.peak_exists
#print axioms Kasumi.PressureWork.peak_accuracy
#print axioms Kasumi.PressureWork.negative_iff
#print axioms Kasumi.PressureWork.positive_iff
#print axioms Kasumi.PressureWork.undecided_iff
