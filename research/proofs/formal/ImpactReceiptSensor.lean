import ImpactSurdObstruction

/-! The additional threshold at a measured site is a strict comparison of integers.
This also handles equality with the measured pressure or temperature. -/
namespace Kasumi.Impact.Envelope.Receipt

variable {d t p q : ℤ} {rows : List Row} {l r i : Fin rows.length}

theorem unbounded_seen (ha : checkTable d rows = true) (hi : checkKnown rows l r i = true) :
    let A := table d rows
    Range A l r Stable (A i).U (A i).U := by
  dsimp only
  letI : Nonempty (Fin rows.length) := ⟨i⟩
  obtain ⟨G,hG,hg⟩ := fill_table (valid ha)
  exact range_measured (known hi) ⟨G,fun y _ => hG y,hg⟩

def clears (rows : List Row) (i : Fin rows.length) (p q : ℤ) :=
  decide (p < (rows.get i).P ∧ q < (rows.get i).T)

theorem capped_seen (hd : 0 < d) (ha : CappedCheck.check d t rows = true)
    (hi : checkKnown rows l r i = true) (hc : clears rows i p q = true) :
    let A := table d rows
    Range A l r (Quadratic.screened (value d t) (target A l r) (value d p) (value d q))
      (A i).U (A i).U := by
  dsimp only
  letI : Nonempty (Fin rows.length) := ⟨i⟩
  obtain ⟨ht,h⟩ := CappedCheck.sound ha
  obtain ⟨G,hG,hg⟩ := tight_table ht h
  have hx := known (d := d) hi
  obtain ⟨hp,hq⟩ := of_decide_eq_true hc
  refine range_measured hx ⟨G,⟨hG,?_,?_⟩,hg⟩
  · rw [hx,(reads_pressure hg i).1]
    exact value_lt hd hp
  rw [hx,(reads_pressure hg i).2]
  exact value_lt hd hq

theorem forbidden (hd : 0 < d) (hi : checkKnown rows l r i = true)
    (hc : clears rows i p q = false) :
    let A := table d rows
    ∀ F, value d p < pval F (target A l r) → value d q < tval F (target A l r) →
      Reads A F → False := by
  dsimp only
  intro F hP hT hr
  have hx := known (d := d) hi
  rw [hx,(reads_pressure hr i).1] at hP
  rw [hx,(reads_pressure hr i).2] at hT
  have hp : p < (rows.get i).P := by
    by_contra! h
    exact (not_lt.mpr (div_le_div_of_nonneg_right (Int.cast_le.mpr h)
      (Int.cast_pos.mpr hd).le)) hP
  have hq : q < (rows.get i).T := by
    by_contra! h
    exact (not_lt.mpr (div_le_div_of_nonneg_right (Int.cast_le.mpr h)
      (Int.cast_pos.mpr hd).le)) hT
  have hpass : clears rows i p q = true := decide_eq_true ⟨hp,hq⟩
  exact Bool.false_ne_true (hc.symm.trans hpass)

theorem reject_seen (hd : 0 < d) (hi : checkKnown rows l r i = true)
    (hc : clears rows i p q = false) :
    let A := table d rows
    ¬ ∃ F, Quadratic.screened (value d t) (target A l r) (value d p) (value d q) F ∧ Reads A F := by
  dsimp only
  rintro ⟨F,⟨_,hP,hT⟩,hr⟩
  exact forbidden hd hi hc F hP hT hr

end Kasumi.Impact.Envelope.Receipt
#print axioms Kasumi.Impact.Envelope.Receipt.unbounded_seen
#print axioms Kasumi.Impact.Envelope.Receipt.capped_seen
#print axioms Kasumi.Impact.Envelope.Receipt.forbidden
#print axioms Kasumi.Impact.Envelope.Receipt.reject_seen
