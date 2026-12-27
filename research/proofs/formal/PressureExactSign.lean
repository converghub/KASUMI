import PressureExactTotal

/-! The three tags have mutually exclusive and exhaustive real-interval meanings. Equality returns an actual maximizing rational parameter. -/
noncomputable section
namespace Kasumi.PressureExact
open PressureWork

def ExactOrder (F : ℝ → ℝ) (q : ℚ) (s : Ordering) :=
  (s = .lt ↔ ∀ t ∈ Domain, F t < q) ∧
  (s = .eq ↔ (∃ t ∈ Domain, F t=q) ∧ (∀ t ∈ Domain, F t ≤ q)) ∧
  (s = .gt ↔ ∃ t ∈ Domain, (q:ℝ) < F t)

variable {F : ℝ → ℝ} {q : ℚ} {r : Report} (h : Certificate F q r)
include h

theorem comparison_at_peak {x : ℝ} (hx : x ∈ Domain) (hp : PeakAt F x) :
    (sign q r = .lt ↔ F x < q) ∧ (sign q r = .eq ↔ F x = q) ∧
    (sign q r = .gt ↔ (q:ℝ) < F x) := by
  have hl : (lower r:ℝ) ≤ F x := h.value.trans_le (hp _ h.inside)
  have hu := h.cap x hx
  unfold sign
  split
  · rename_i he
    have hgt : (q:ℝ) < F x := lt_of_lt_of_le (by exact_mod_cast he) hl
    simp [hgt,hgt.ne',not_lt.mpr hgt.le]
  rename_i hn
  split
  · rename_i he
    have hlt : F x < q := hu.trans_lt (by exact_mod_cast he)
    simp [hlt,hlt.ne,not_lt.mpr hlt.le]
  rename_i hn'
  have he := ((finished q r).mp h.closed).resolve_left hn
  have hz := he.resolve_left hn'
  have hh : upper r=q := le_antisymm (hz.trans_le (le_of_not_gt hn)) (le_of_not_gt hn')
  rw [hh] at hu hz
  rw [←hz] at hl
  simp [le_antisymm hu hl]

theorem exact_sign {x : ℝ} (hx : x ∈ Domain) (hp : PeakAt F x) :
    ExactOrder F q (sign q r) := by
  obtain ⟨hl,he,hg⟩ := comparison_at_peak h hx hp
  refine ⟨hl.trans ⟨fun h' t ht => (hp t ht).trans_lt h',fun h' => h' x hx⟩,
    he.trans ⟨fun h' => ⟨⟨x,hx,h'⟩,fun t ht => (hp t ht).trans h'.le⟩,?_⟩,
    hg.trans ⟨fun h' => ⟨x,hx,h'⟩,?_⟩⟩
  · rintro ⟨⟨t,ht,ht'⟩,hs⟩
    exact le_antisymm (hs x hx) (ht'.ge.trans (hp t ht))
  rintro ⟨t,ht,ht'⟩
  exact ht'.trans_le (hp t ht)

theorem equality_witness (he : sign q r = .eq) :
    lower r = q ∧ upper r = q ∧ F r.atParam=q ∧ PeakAt F r.atParam := by
  unfold sign at he
  split at he
  · cases he
  rename_i hn
  split at he
  · cases he
  rename_i hn'
  have hz := (((finished q r).mp h.closed).resolve_left hn).resolve_left hn'
  have hh : upper r=q := le_antisymm (hz.trans_le (le_of_not_gt hn)) (le_of_not_gt hn')
  have hl := hz.symm.trans hh
  have hv : F r.atParam=q := by rw [←h.value,hl]
  exact ⟨hl,hh,hv,fun t ht => by rw [hv,←hh];exact h.cap t ht⟩

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.comparison_at_peak
#print axioms Kasumi.PressureExact.exact_sign
#print axioms Kasumi.PressureExact.equality_witness
