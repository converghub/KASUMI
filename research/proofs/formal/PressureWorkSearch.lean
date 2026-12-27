import PressureWorkCuts

/-! A rejected half need only be below the incumbent plus its own shortfall. The largest shortfall suffices. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {F : ℝ → ℝ} {o : ℝ → Cut} {s : Search}
  (he : Envelope F o) (ok : Guarded F o s)

theorem search_fields (o : ℝ → Cut) (s : Search) :
    (refineSearch o s).candidate=track o s ∧
    (refineSearch o s).slack=max s.slack (o (center s)).defect ∧
    (refineSearch o s).right-(refineSearch o s).left=(s.right-s.left)/2 := by
  simp only [refineSearch]
  split_ifs <;> exact ⟨rfl,rfl,by simp only [center]; ring⟩

include ok in
theorem kept_endpoints :
    0 ≤ (refineSearch o s).left ∧
      (refineSearch o s).left ≤ (refineSearch o s).right ∧
      (refineSearch o s).right ≤ 1 := by
  obtain ⟨hl,hr⟩ := halves ok
  simp only [refineSearch]
  split_ifs
  · exact ⟨(center_inside ok).1,hr,ok.finish⟩
  exact ⟨ok.start,hl,(center_inside ok).2⟩

include he ok in
theorem guard_next : Guarded F o (refineSearch o s) := by
  obtain ⟨hl,hr,ht⟩ := kept_endpoints ok
  obtain ⟨hx,hw,_⟩ := search_fields o s
  obtain ⟨hc,hv⟩ := track_choice ok
  refine ⟨hl,hr,ht,hx.symm ▸ hc,?_⟩
  intro y hy hn
  rw [hx,hw,hv]
  by_cases hm : y ∈ Set.Icc s.left s.right
  · have hh := he.upper (center s) (center_inside ok) y hy
    have hb : (y-center s)*(o (center s)).rate ≤ 0 := by
      simp only [refineSearch] at hn
      split_ifs at hn with hp
      · exact mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (le_of_not_ge fun hi => hn ⟨hi,hm.2⟩)) hp
      exact mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (le_of_not_ge fun hi => hn ⟨hm.1,hi⟩)) (le_of_not_ge hp)
    refine le_trans ?_ (add_le_add (le_max_right ..) (le_max_right ..))
    unfold line at hh
    unfold floorAt
    linarith only [hh,hb]
  exact (ok.safe y hy hm).trans (add_le_add (le_max_left ..) (le_max_left ..))

include he
theorem search_valid (n : ℕ) : Guarded F o (sequence o n) := by
  induction n with
  | zero => exact initial_guard ..
  | succ n ih => exact guard_next he ih

omit he in
theorem search_width (o : ℝ → Cut) (n : ℕ) :
    (sequence o n).right-(sequence o n).left=1/2^n := by
  induction n with
  | zero => simp [sequence,SearchStart]
  | succ n ih =>
    rw [sequence,(search_fields ..).2.2,ih,pow_succ]
    ring

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.search_fields
#print axioms Kasumi.PressureWork.kept_endpoints
#print axioms Kasumi.PressureWork.guard_next
#print axioms Kasumi.PressureWork.search_valid
#print axioms Kasumi.PressureWork.search_width
