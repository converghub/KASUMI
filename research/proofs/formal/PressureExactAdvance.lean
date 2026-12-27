import PressureExactBand

/-! Every unresolved transition preserves the selected real peak. Either the value gap is still below the dyadic radius times the slope bound, or a prescribed rational peak has not yet reached its reconstruction depth. -/
noncomputable section
namespace Kasumi.PressureExact
open PressureWork

variable {F : ℝ → ℝ} {o : Reader} {M x : ℝ} {w z : Window} {t q : ℚ} {r : Report}
    (hc : Calibrated F o M) (hx : x ∈ Domain) (hp : PeakAt F x) (h : Contains x w)

include hc hx hp h

theorem stage_sound (he : stage o q w = .inl r) : Certificate F q r := by
  obtain ⟨h₀,h₁⟩ := accept_stage o q w r he
  have hs : ∃ t ∈ Set.Icc w.low w.high, r = point o w t := by
    rcases h₀ with h₀|h₀
    · exact ⟨_,center_inside h,h₀⟩
    exact ⟨_,proposed_inside h,h₀⟩
  obtain ⟨t,ht,rfl⟩ := hs
  exact ⟨admissible h ht,hc.value _ (admissible h ht),
    fun y hy => (hp y hy).trans (sample_band hc hx hp h ht).2,h₁⟩

theorem keep_midpoint (ha : ¬complete q (point o w (center w))=true) :
    Contains x (branch w (o (center w)).slope) := by
  have hn : (o (center w)).slope ≠ 0 := by
    intro hz
    apply ((pending _ _).mp ha).2.2
    simp [upper,point,gain,hz]
  have hm := admissible h (center_inside h)
  have hs := (hp _ hm).trans (hc.line _ hm x hx)
  have ht := (le_add_iff_nonneg_right _).mp hs
  refine halved h _ ?_ ?_
  · intro hd
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left ht (by exact_mod_cast hd))
  intro hd
  have hneg : ((o (center w)).slope:ℝ) < 0 := by exact_mod_cast lt_of_le_of_ne hd hn
  exact sub_nonpos.mp (nonpos_of_mul_nonneg_left ht hneg)

theorem keep_peak (he : stage o q w = .inr z) :
    Contains x z ∧ z.depth=w.depth+1 := by
  obtain ⟨ha,_,rfl⟩ := continue_stage o q w z he
  exact ⟨keep_midpoint hc hx hp h ha,by unfold branch; split <;> rfl⟩

theorem midpoint_bound (ha : ¬complete q (point o w (center w))=true) :
    |F x-q| ≤ M/(2:ℝ)^(w.depth+1) := by
  obtain ⟨hl,hu,_⟩ := (pending _ _).mp ha
  have hl' : (lower (point o w (center w)):ℝ) ≤ q := by exact_mod_cast hl
  have hu' : (q:ℝ) ≤ upper (point o w (center w)) := by exact_mod_cast hu
  obtain ⟨hb,ht⟩ := sample_band hc hx hp h (center_inside h)
  apply le_trans _ (precision hc h)
  exact abs_sub_le_iff.mpr ⟨sub_le_sub ht hl',sub_le_sub hu' hb⟩

theorem pending_accuracy (he : stage o q w = .inr z) :
    |F x-q| ≤ M/(2:ℝ)^(w.depth+1) :=
  midpoint_bound hc hx hp h (continue_stage o q w z he).1

theorem attained_sample (ht : t ∈ Set.Icc w.low w.high) (ht' : (t:ℝ)=x) :
    complete q (point o w t)=true := by
  subst x
  have hl : (w.low:ℝ) ∈ Domain := admissible h ⟨le_rfl,(window_order h).le⟩
  have hr : (w.high:ℝ) ∈ Domain := admissible h ⟨(window_order h).le,le_rfl⟩
  have he : (gain w t (o t).slope:ℝ) ≤ 0 := by
    rw [gain_formula]
    exact max_le (hc.peak _ hx hp _ hl) (hc.peak _ hx hp _ hr)
  have hs : gain w t (o t).slope=0 :=
    le_antisymm (by exact_mod_cast he) (gain_nonneg _ ht _)
  apply (finished _ _).mpr
  exact Or.inr (Or.inr (by simp only [upper,point,hs,add_zero]))

theorem pending_height (he : stage o q w = .inr z) {p d : ℕ}
    (hd : 0<d) (hr : x=(p:ℝ)/d) : 2^w.depth ≤ (p+d)^2 := by
  by_contra! hn
  exact (continue_stage o q w z he).2.1
    (attained_sample hc hx hp h (proposed_inside h) (unique_candidate h hd hr hn))

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.stage_sound
#print axioms Kasumi.PressureExact.keep_midpoint
#print axioms Kasumi.PressureExact.keep_peak
#print axioms Kasumi.PressureExact.midpoint_bound
#print axioms Kasumi.PressureExact.pending_accuracy
#print axioms Kasumi.PressureExact.attained_sample
#print axioms Kasumi.PressureExact.pending_height
