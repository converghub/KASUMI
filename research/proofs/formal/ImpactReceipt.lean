import ImpactReceiptWeights

/-! A successful integer check yields an audited real ticket for the shock corner.
The measurement table, jump and ticket have separate checks. -/
namespace Kasumi.Impact.Envelope.Receipt

def ceiling (d : ℤ) (a : Row) (τ s P T : ℤ) : ℤ :=
  a.U*d + P*(a.τ-τ) + T*(s-a.s)

def checkProbe {n : ℕ} (d τ s : ℤ) (t : Witness n) (a : Row) : Bool :=
  decide ((a.τ ≠ τ ∨ a.s ≠ s) ∧ plane d a τ s ≤ t.L*d ∧ t.H*d ≤ ceiling d a τ s t.P t.T)

def checkTicket (d : ℤ) (rows : List Row) (l r : Fin rows.length) (t : Witness rows.length) :
    Bool :=
  let τ := (rows.get r).τ
  let s := (rows.get l).s
  decide (0 < d ∧ t.L < t.H ∧ 0 ≤ t.P ∧ 0 ≤ t.T ∧ plane d (rows.get t.base) τ s = t.L*d) &&
    rows.all (checkProbe d τ s t) && checkWeights rows l r t

variable {d : ℤ} {rows : List Row} {l r : Fin rows.length} {t : Witness rows.length}

theorem ceiling_value (hd : 0 < d) (a : Row) (τ s P T : ℤ) :
    value d a.U + value d P * (value d a.τ - value d τ) +
      value d T * (value d s - value d a.s) = value (d*d) (ceiling d a τ s P T) := by
  rw [value_sub, value_sub, value_scale hd a.U]
  simp only [ceiling, value, Int.cast_add, Int.cast_mul, div_mul_div_comm, add_div]

theorem audited (hv : Valid (table d rows)) (h : checkTicket d rows l r t = true) :
    Audited (table d rows) (table d rows r).τ (table d rows l).s
      (value d t.L) (value d t.H) (ticket d t) := by
  simp only [checkTicket, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hd,hLH,hP,hT,he⟩ := of_decide_eq_true h.1.1
  have hp := fun i : Fin rows.length => of_decide_eq_true (h.1.2 _ (rows.get_mem i))
  refine ⟨hv, (hv.1 r).1, ?_, value_lt hd hLH, ?_, ?_, value_nonneg hd hP,
    value_nonneg hd hT, ?_, weights hd h.2⟩
  · intro i
    exact (hp i).1.imp (value_ne hd) (value_ne hd)
  · intro i
    change supportPlane (reading d (rows.get i)) (value d (rows.get r).τ)
      (value d (rows.get l).s) ≤ value d t.L
    rw [plane_value hd, value_scale hd t.L]
    exact value_le (mul_pos hd hd) (hp i).2.1
  · change supportPlane (reading d (rows.get t.base)) (value d (rows.get r).τ)
      (value d (rows.get l).s) = value d t.L
    rw [plane_value hd, value_scale hd t.L, he]
  · intro i
    simp only [table, reading, ticket]
    rw [ceiling_value hd, value_scale hd t.H]
    exact value_le (mul_pos hd hd) (hp i).2.2

end Kasumi.Impact.Envelope.Receipt
#print axioms Kasumi.Impact.Envelope.Receipt.ceiling_value
#print axioms Kasumi.Impact.Envelope.Receipt.audited
