import bath_strip

/-! Integral conservation for continuous characteristic solutions.
Integrate over the fixed rectangle in (time, initial characteristic label)
and separate the entrance and exit traces at the two corners. -/

noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory Kasumi.Antiplane

variable {v F : Field} {t : ℝ}

def atEntrance (v : Field) (y : ℝ) := v (enter y) (enter y+y)
def atExit (v : Field) (t y : ℝ) := v (leave t y) (leave t y+y)

theorem entrance_cont (hv : Box 0 1 1 v) (ht : t ∈ slab) :
    ContinuousOn (atEntrance v) (Icc (-t) 1) := by
  have h : Continuous enter := continuous_const.max continuous_id.neg
  exact hv.comp (h.prodMk (h.add continuous_id)).continuousOn fun _ hy =>
    ⟨(residence ht hy).1,(residence ht hy).2.1⟩

theorem exit_cont (hv : Box 0 1 1 v) (ht : t ∈ slab) :
    ContinuousOn (atExit v t) (Icc (-t) 1) := by
  have h : Continuous (leave t) := continuous_const.min (continuous_const.sub continuous_id)
  exact hv.comp (h.prodMk (h.add continuous_id)).continuousOn fun _ hy =>
    ⟨(residence ht hy).2.2.1,(residence ht hy).2.2.2.1⟩

theorem entrance_total (hv : Box 0 1 1 v) (ht : t ∈ slab) :
    (∫ y in (-t)..1, atEntrance v y) =
      (∫ s in (0:ℝ)..t, v s 0) + ∫ x in (0:ℝ)..1, v 0 x := by
  have h := entrance_cont hv ht
  have hl := neg_nonpos.mpr ht.1
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((h.mono (Icc_subset_Icc_right zero_le_one)).intervalIntegrable_of_Icc hl)
    ((h.mono (Icc_subset_Icc_left hl)).intervalIntegrable_of_Icc zero_le_one)]
  apply congrArg₂ (· + ·)
  · have he := intervalIntegral.integral_comp_neg (a := -t) (b := 0) (fun s => v s 0)
    rw [neg_neg,neg_zero] at he
    rw [← he]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hl]
    intro y hy
    simp [atEntrance,enter,max_eq_right (neg_nonneg.mpr hy.2)]
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro y hy
    simp [atEntrance,enter,max_eq_left (neg_nonpos.mpr hy.1)]

theorem exit_total (hv : Box 0 1 1 v) (ht : t ∈ slab) :
    (∫ y in (-t)..1, atExit v t y) =
      (∫ x in (0:ℝ)..1, v t x) + ∫ s in (0:ℝ)..t, v s 1 := by
  have h := exit_cont hv ht
  have hl : -t ≤ 1-t := by linarith
  have hu : 1-t ≤ 1 := by linarith only [ht.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((h.mono (Icc_subset_Icc_right hu)).intervalIntegrable_of_Icc hl)
    ((h.mono (Icc_subset_Icc_left hl)).intervalIntegrable_of_Icc hu)]
  apply congrArg₂ (· + ·)
  · have he := intervalIntegral.integral_comp_add_left (a := -t) (b := 1-t) (v t) t
    rw [add_neg_cancel,add_sub_cancel] at he
    rw [← he]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hl]
    intro y hy
    simp [atExit,leave,min_eq_left (show t ≤ 1-y by linarith only [hy.2])]
  · have he := intervalIntegral.integral_comp_sub_left (a := 1-t) (b := 1) (fun s => v s 1) 1
    rw [sub_self,sub_sub_cancel] at he
    rw [← he]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hu]
    intro y hy
    simp [atExit,leave,min_eq_right (show 1-y ≤ t by linarith only [hy.1])]

theorem transport_balance (hv : Box 0 1 1 v) (hf : Box 0 1 1 F) (ha : Along v F)
    {t : ℝ} (ht : t ∈ slab) :
    (∫ x in (0:ℝ)..1, v t x) - (∫ x in (0:ℝ)..1, v 0 x) =
      (∫ r in (0:ℝ)..t, v r 0 - v r 1) + volumeWork 0 1 t F := by
  have hl : -t ≤ 1 := by linarith only [ht.1]
  have he : volumeWork 0 1 t F =
      ∫ r in (0:ℝ)..t, ∫ y in (-t)..1, raySource F r y := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    exact fun r hr => (ray_horizontal F hr).symm
  have hh : (∫ y in (-t)..1, ∫ r in (0:ℝ)..t, raySource F r y) =
      ∫ y in (-t)..1, atExit v t y - atEntrance v y := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hl]
    exact fun y hy => ray_vertical ha ht hy
  have hc (x : ℝ) (hx : x ∈ slab) :
      IntervalIntegrable (fun r => v r x) volume 0 t := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht.1
    exact hv.comp (continuousOn_id.prodMk continuousOn_const) fun _ hs =>
      ⟨⟨hs.1,hs.2.trans ht.2⟩,hx⟩
  rw [he,ray_swap hf ht,hh,
    intervalIntegral.integral_sub ((exit_cont hv ht).intervalIntegrable_of_Icc hl)
      ((entrance_cont hv ht).intervalIntegrable_of_Icc hl),exit_total hv ht,entrance_total hv ht,
    intervalIntegral.integral_sub (hc 0 ⟨le_rfl,zero_le_one⟩) (hc 1 ⟨zero_le_one,le_rfl⟩)]
  ring

end Kasumi.Bath
end
#print axioms Kasumi.Bath.entrance_cont
#print axioms Kasumi.Bath.exit_cont
#print axioms Kasumi.Bath.entrance_total
#print axioms Kasumi.Bath.exit_total
#print axioms Kasumi.Bath.transport_balance
