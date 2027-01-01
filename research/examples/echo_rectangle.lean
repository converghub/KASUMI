import echo_mechanics

/-! Integral balances in travel coordinates. The front and the material
contact may cut the interior of the rectangle, meet its corners, or lie
outside it. No pointwise derivative of the incident signal is used. -/
noncomputable section
namespace Kasumi.Echo
open Set Filter MeasureTheory Kasumi.Bath

def materialV (w : Signal) (t x : ℝ) := if x ≤ front w t then vel w t x else 0
def materialP (w : Signal) (t x : ℝ) := if x ≤ front w t then stress w t x else 0
def shortening (w : Signal) (t x : ℝ) :=
  if x ≤ front w t then stress w t x + (if 0 < x then offset else 0) else 0

theorem finite_cut {F f : ℝ → ℝ} {a b : ℝ} {S : Set ℝ}
    (h : a ≤ b) (hc : ContinuousOn F (Icc a b))
    (hi : IntervalIntegrable f volume a b) (hs : S.Finite)
    (hd : ∀ z ∈ Ioo a b, z ∉ S → HasDerivAt F (f z) z) :
    (∫ z in a..b, f z) = F b - F a := by
  induction S, hs using Set.Finite.induction_on generalizing a b with
  | empty =>
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h hc
      (fun z hz => hd z hz (by simp)) hi
  | @insert c s _ _ ih =>
    by_cases hm : c ∈ Ioo a b
    · obtain ⟨hl,hr⟩ := IntervalIntegrable.trans_iff
        (show c ∈ uIcc a b from Icc_subset_uIcc ⟨hm.1.le,hm.2.le⟩) |>.mp hi
      have ha := ih hm.1.le (hc.mono (Icc_subset_Icc_right hm.2.le)) hl
        (fun z hz hzs => hd z ⟨hz.1,hz.2.trans hm.2⟩
          (fun h => (mem_insert_iff.mp h).elim hz.2.ne hzs))
      have hb := ih hm.2.le (hc.mono (Icc_subset_Icc_left hm.1.le)) hr
        (fun z hz hzs => hd z ⟨hm.1.trans hz.1,hz.2⟩
          (fun h => (mem_insert_iff.mp h).elim hz.1.ne' hzs))
      rw [← intervalIntegral.integral_add_adjacent_intervals hl hr,ha,hb]
      ring
    · exact ih h hc hi (fun z hz hzs =>
        hd z hz (fun h' => (mem_insert_iff.mp h').elim (fun he => hm (he ▸ hz)) hzs))

theorem front_increasing (w : Signal) : StrictMono (front w) := by
  intro s t h
  have hf : foot w 1 s < foot w 1 t := (clock_strict w one_pos.le).lt_iff_lt.mp
    (by rw [clock_foot w one_pos.le,clock_foot w one_pos.le]; exact h)
  exact sub_pos.mp ((mul_pos (by norm_num) (sub_pos.mpr hf)).trans_le
    (primitive_increment w hf.le).1)

theorem outside_time (w : Signal) {t x : ℝ} (ht : 0 < t) (hx : front w t < x) :
    HasDerivAt (fun s => move w s x) 0 t ∧ HasDerivAt (fun s => impulse w s x) 0 t := by
  have h₀ := Ioi_mem_nhds ht
  have h₁ := (front_deriv w t).continuousAt.eventually (Iio_mem_nhds hx)
  constructor
  · apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [h₀,h₁] with s hs hl
    exact (ahead_front w (le_of_lt hs) (le_of_lt hl)).1
  · apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [h₀,h₁] with s hs hl
    exact (ahead_front w (le_of_lt hs) (le_of_lt hl)).2

theorem outside_space (w : Signal) {t x : ℝ} (ht : 0 ≤ t) (hx : front w t < x) :
    HasDerivAt (move w t) 0 x ∧ HasDerivAt (impulse w t) 0 x := by
  have h₂ := Ioi_mem_nhds hx
  constructor
  · apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [h₂] with y hy
    exact (ahead_front w ht (le_of_lt hy)).1
  · apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [h₂] with y hy
    exact (ahead_front w ht (le_of_lt hy)).2

theorem behind_integrable {f : ℝ → ℝ} {s t : ℝ} {P : ℝ → Prop} [DecidablePred P]
    (hi : IntervalIntegrable f volume s t) (hm : MeasurableSet {r | P r}) :
    IntervalIntegrable (fun r => if P r then f r else 0) volume s t := by
  convert intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp hi).indicator hm) using 1
  ext z
  by_cases hz : P z <;> simp [Set.indicator,hz]

theorem time_integrable (w : Signal) (s t x : ℝ) :
    IntervalIntegrable (fun r => materialV w r x) volume s t ∧
    IntervalIntegrable (fun r => materialP w r x) volume s t := by
  have hf : Continuous (front w) := continuous_iff_continuousAt.mpr
    fun r => (front_deriv w r).continuousAt
  have hm : MeasurableSet {r | x ≤ front w r} := (isClosed_le continuous_const hf).measurableSet
  have hv : Continuous (fun r => vel w r x) :=
    (local_cont w).1.comp (continuous_id.prodMk continuous_const)
  have hp : Continuous (fun r => stress w r x) :=
    (local_cont w).2.comp (continuous_id.prodMk continuous_const)
  exact ⟨behind_integrable (hv.intervalIntegrable _ _) hm,
    behind_integrable (hp.intervalIntegrable _ _) hm⟩

theorem space_integrable (w : Signal) (t x y : ℝ) :
    IntervalIntegrable (materialV w t) volume x y ∧
    IntervalIntegrable (shortening w t) volume x y := by
  have hm : MeasurableSet {r | r ≤ front w t} := measurableSet_Iic
  have hv : Continuous (vel w t) :=
    (local_cont w).1.comp (continuous_const.prodMk continuous_id)
  have hp : Continuous (stress w t) :=
    (local_cont w).2.comp (continuous_const.prodMk continuous_id)
  have hd : IntervalIntegrable (fun z : ℝ => if 0 < z then offset else 0) volume x y :=
    behind_integrable (f := fun _ => offset) intervalIntegrable_const measurableSet_Ioi
  exact ⟨behind_integrable (hv.intervalIntegrable _ _) hm,
    behind_integrable ((hp.intervalIntegrable _ _).add hd) hm⟩

theorem finite_cut_minus {F f : ℝ → ℝ} {a b : ℝ} {S : Set ℝ}
    (h : a ≤ b) (hc : ContinuousOn F (Icc a b))
    (hi : IntervalIntegrable f volume a b) (hs : S.Finite)
    (hd : ∀ z ∈ Ioo a b, z ∉ S → HasDerivAt F (-(f z)) z) :
    (∫ z in a..b, f z) = F a - F b := by
  have hh := finite_cut (f := fun z => -f z) h hc hi.neg hs hd
  rw [intervalIntegral.integral_neg] at hh
  linarith only [hh]

theorem slice_continuity {F : ℝ → ℝ → ℝ} (h : Continuous (Function.uncurry F)) (x t : ℝ) :
    Continuous (fun r => F r x) ∧ Continuous (F t) :=
  ⟨h.comp (continuous_id.prodMk continuous_const),h.comp (continuous_const.prodMk continuous_id)⟩

theorem time_flux (w : Signal) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : ℝ) :
    (∫ r in s..t, materialV w r x) = move w t x - move w s x ∧
    (∫ r in s..t, materialP w r x) = impulse w s x - impulse w t x := by
  have hS : {r | front w r = x}.Finite := Set.Subsingleton.finite
    (fun _ ha _ hb => (front_increasing w).injective (Eq.trans ha (Eq.symm hb)))
  have hl := (slice_continuity (move_cont w) x t).1
  have hh := (slice_continuity (impulse_cont w) x t).1
  obtain ⟨hv,hp⟩ := time_integrable w s t x
  constructor
  · refine finite_cut hst hl.continuousOn hv hS ?_
    intro z hz hn
    rcases lt_or_gt_of_ne (show front w z ≠ x from hn) with h|h
    · rw [materialV,if_neg (not_le.mpr h)]
      exact (outside_time w (hs.trans_lt hz.1) h).1
    · rw [materialV,if_pos h.le]
      exact (behind_front w z x h).1
  · refine finite_cut_minus hst hh.continuousOn hp hS ?_
    intro z hz hn
    rcases lt_or_gt_of_ne (show front w z ≠ x from hn) with h|h
    · rw [materialP,if_neg (not_le.mpr h)]
      rw [neg_zero]
      exact (outside_time w (hs.trans_lt hz.1) h).2
    · rw [materialP,if_pos h.le]
      exact (behind_front w z x h).2.1

theorem space_amount (w : Signal) {t x y : ℝ} (ht : 0 ≤ t) (hxy : x ≤ y) :
    (∫ z in x..y, shortening w t z) = move w t x - move w t y ∧
    (∫ z in x..y, materialV w t z) = impulse w t y - impulse w t x := by
  have hS : ({0,front w t} : Set ℝ).Finite := (finite_singleton _).insert _
  have hl := (slice_continuity (move_cont w) x t).2
  have hh := (slice_continuity (impulse_cont w) x t).2
  obtain ⟨hv,hc⟩ := space_integrable w t x y
  constructor
  · refine finite_cut_minus hxy hl.continuousOn hc hS ?_
    intro z _ hn
    have hz : z ≠ 0 := fun he => hn (mem_insert_iff.mpr (Or.inl he))
    have hf : z ≠ front w t := fun he => hn (mem_insert_iff.mpr (Or.inr he))
    rcases lt_or_gt_of_ne hf with h|h
    · rw [shortening,if_pos h.le]
      rw [neg_add_rev,add_comm,← sub_eq_add_neg]
      exact (behind_front w t z h).2.2.2 hz
    · rw [shortening,if_neg (not_le.mpr h)]
      rw [neg_zero]
      exact (outside_space w ht h).1
  · refine finite_cut hxy hh.continuousOn hv (finite_singleton (front w t)) ?_
    intro z _ hn
    rcases lt_or_gt_of_ne (show z ≠ front w t from hn) with h|h
    · rw [materialV,if_pos h.le]
      exact (behind_front w t z h).2.2.1
    · rw [materialV,if_neg (not_le.mpr h)]
      exact (outside_space w ht h).2

theorem rectangle_balance (w : Signal) {s t x y : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hxy : x ≤ y) :
    ((∫ z in x..y, shortening w t z) - (∫ z in x..y, shortening w s z) +
      (∫ r in s..t, materialV w r y - materialV w r x) = 0) ∧
    ((∫ z in x..y, materialV w t z) - (∫ z in x..y, materialV w s z) +
      (∫ r in s..t, materialP w r y - materialP w r x) = 0) := by
  obtain ⟨hVx,hPx⟩ := time_integrable w s t x
  obtain ⟨hVy,hPy⟩ := time_integrable w s t y
  obtain ⟨hx,hp⟩ := time_flux w hs hst x
  obtain ⟨hy,hq⟩ := time_flux w hs hst y
  obtain ⟨hs₁,hs₂⟩ := space_amount w hs hxy
  obtain ⟨ht₁,ht₂⟩ := space_amount w (hs.trans hst) hxy
  rw [hs₁,ht₁,hs₂,ht₂,intervalIntegral.integral_sub hVy hVx,
    intervalIntegral.integral_sub hPy hPx,hx,hp,hy,hq]
  constructor <;> ring

end Kasumi.Echo
end
#print axioms Kasumi.Echo.finite_cut
#print axioms Kasumi.Echo.front_increasing
#print axioms Kasumi.Echo.outside_time
#print axioms Kasumi.Echo.outside_space
#print axioms Kasumi.Echo.behind_integrable
#print axioms Kasumi.Echo.time_integrable
#print axioms Kasumi.Echo.space_integrable
#print axioms Kasumi.Echo.finite_cut_minus
#print axioms Kasumi.Echo.slice_continuity
#print axioms Kasumi.Echo.time_flux
#print axioms Kasumi.Echo.space_amount
#print axioms Kasumi.Echo.rectangle_balance
