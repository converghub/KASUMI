import medium_tube
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! One validated time step given a derivative inclusion on an open set.
No compactness of state balls or convexity of the admissible set is required. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Set Filter MeasureTheory
open scoped Topology ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} {y d : ℝ → E} {U V D : Set E}

/-- Before the first exit, the average derivative lies in the prescribed
closed convex set. No derivative inclusion at the right endpoint is needed. -/
theorem step_average (hab : a < b) (hd : IsClosed D) (hc : Convex ℝ D)
    (h : ∀ t ∈ Icc a b, HasDerivAt y (d t) t) (hcont : ContinuousOn d (Icc a b))
    (hD : ∀ t ∈ Ioo a b, d t ∈ D) :
    ∃ w ∈ D, y b = y a + (b-a) • w := by
  have hint : IntervalIntegrable d volume a b := hcont.intervalIntegrable_of_Icc hab.le
  have ha : ∀ᵐ t ∂volume.restrict (Ioc a b), d t ∈ D := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact (ae_restrict_mem measurableSet_Ioo).mono hD
  have hp : volume (Ioc a b) ≠ 0 := by
    rw [Real.volume_Ioc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  have hf : volume (Ioc a b) ≠ ∞ := measure_Ioc_lt_top.ne
  refine ⟨_,hc.set_average_mem hd hp hf ha hint.1,?_⟩
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := y) (by rw [uIcc_of_le hab.le]; exact h) hint
  rw [intervalIntegral.integral_of_le hab.le,← measure_smul_setAverage d hf,
    Real.volume_real_Ioc_of_le hab.le] at he
  simp only [he,add_sub_cancel]

/-- The local derivative tests hold only as long as the state is in U.
A first exit would have to belong to U by the same closed average bound. -/
theorem step_enclosure (hab : a ≤ b) (hu : IsOpen U) (hd : IsClosed D) (hc : Convex ℝ D)
    (h : ∀ t ∈ Icc a b, HasDerivAt y (d t) t)
    (hcont : ContinuousOn d (Icc a b)) (hs : y a ∈ U)
    (hD : ∀ t ∈ Icc a b, y t ∈ U → d t ∈ D)
    (hU : ∀ s ∈ Icc (0:ℝ) (b-a), ∀ w ∈ D, y a + s • w ∈ U)
    (hV : ∀ w ∈ D, y a + (b-a) • w ∈ V) :
    (∀ t ∈ Icc a b, y t ∈ U) ∧ y b ∈ V := by
  have safe (t : ℝ) (ht : t ∈ Icc a b) : y t ∈ U := by
    by_contra he
    have hy : ContinuousOn y (Icc a b) := HasDerivAt.continuousOn h
    have hclosed := hy.preimage_isClosed_of_isClosed isClosed_Icc hu.isClosed_compl
    obtain ⟨c,⟨hs',hout⟩,hmin⟩ := (isCompact_Icc.of_isClosed_subset hclosed
      inter_subset_left).exists_isLeast ⟨t,ht,he⟩
    have hlt : a < c := lt_of_le_of_ne hs'.1 (by rintro rfl; exact hout hs)
    have hsub : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hs'.2
    obtain ⟨w,hw,hc⟩ := step_average hlt hd hc (fun s h' => h s (hsub h'))
      (hcont.mono hsub) (fun s h' => by
        have hi := hsub (Ioo_subset_Icc_self h')
        apply hD s hi
        by_contra hx
        exact not_le.mpr h'.2 (hmin ⟨hi,hx⟩))
    apply hout
    rw [hc]
    exact hU _ ⟨sub_nonneg.mpr hs'.1,sub_le_sub hs'.2 le_rfl⟩ w hw
  refine ⟨safe,?_⟩
  rcases hab.eq_or_lt with rfl|hlt
  · simpa only [sub_self,zero_smul,add_zero] using hV _ (hD a ⟨le_rfl,le_rfl⟩ hs)
  · obtain ⟨w,hw,he⟩ := step_average hlt hd hc h hcont (fun t ht =>
      hD t (Ioo_subset_Icc_self ht) (safe t (Ioo_subset_Icc_self ht)))
    rw [he]
    exact hV w hw

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.step_average
#print axioms Kasumi.FreeBoundary.Medium.step_enclosure
