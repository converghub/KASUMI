import ImpactReceiptTable

/-! Three integer weights with a separate positive denominator.
A shorter support may repeat an index with weight zero. -/
namespace Kasumi.Impact.Envelope.Receipt

structure Witness (n : ℕ) where
  L : ℤ
  H : ℤ
  P : ℤ
  T : ℤ
  base : Fin n
  index : Fin 3 → Fin n
  W : ℤ
  w : Fin 3 → ℤ

noncomputable def ticket {n : ℕ} (d : ℤ) (t : Witness n) : Ticket (Fin n) :=
  ⟨t.base, t.index, fun i => value t.W (t.w i), value d t.P, value d t.T⟩

def sumThree (x : Fin 3 → ℤ) : ℤ := x 0 + x 1 + x 2

def weighted (w x : Fin 3 → ℤ) : ℤ := sumThree (fun i => w i * x i)

def checkWeights (rows : List Row) (l r : Fin rows.length) (t : Witness rows.length) : Bool :=
  let a := fun i => rows.get (t.index i)
  decide (0 < t.W ∧ (∀ i, 0 ≤ t.w i) ∧ sumThree t.w = t.W ∧
    weighted t.w (fun i => (a i).τ - (rows.get r).τ) ≤ 0 ∧
    weighted t.w (fun i => (rows.get l).s - (a i).s) ≤ 0 ∧
    weighted t.w (fun i => (a i).U) = t.W * t.H)

variable {d W : ℤ} {w x : Fin 3 → ℤ}
variable {rows : List Row} {l r : Fin rows.length} {t : Witness rows.length}

theorem value_sub (d u v : ℤ) :
    value d u - value d v = value d (u-v) := by
  rw [value, value, value, Int.cast_sub, sub_div]

theorem unit_mass (hW : 0 < W) (h : sumThree w = W) :
    ∑ i, value W (w i) = 1 := by
  rw [Fin.sum_univ_three]
  simp only [value, ← add_div, ← Int.cast_add]
  rw [show w 0 + w 1 + w 2 = W from h]
  exact div_self (Int.cast_pos.mpr hW).ne'

theorem weighted_value (W d : ℤ) (w x : Fin 3 → ℤ) :
    ∑ i, value W (w i) * value d (x i) = value (W*d) (weighted w x) := by
  simp only [Fin.sum_univ_three, value, weighted, sumThree, Int.cast_add, Int.cast_mul,
    div_mul_div_comm, add_div]

theorem weighted_nonpos (hW : 0 < W) (hd : 0 < d) (hx : weighted w x ≤ 0) :
    ∑ i, value W (w i) * value d (x i) ≤ 0 := by
  rw [weighted_value]
  exact div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hx)
    (Int.cast_nonneg.mpr (mul_pos hW hd).le)

theorem weights (hd : 0 < d) (h : checkWeights rows l r t = true) :
    let A := table d rows
    let q := ticket d t
    (∀ i, 0 ≤ q.w i) ∧ (∑ i, q.w i) = 1 ∧
    (∑ i, q.w i * ((A (q.index i)).τ - (A r).τ)) ≤ 0 ∧
    (∑ i, q.w i * ((A l).s - (A (q.index i)).s)) ≤ 0 ∧
    (∑ i, q.w i * (A (q.index i)).U) = value d t.H := by
  unfold checkWeights at h
  obtain ⟨hW,hw,hm,hτ,hs,hU⟩ := of_decide_eq_true h
  refine ⟨fun j => value_nonneg hW (hw j), unit_mass hW hm, ?_, ?_, ?_⟩
  · simp only [ticket, table, reading, value_sub]
    exact weighted_nonpos hW hd hτ
  · simp only [ticket, table, reading, value_sub]
    exact weighted_nonpos hW hd hs
  · simp only [ticket, table, reading]
    rw [weighted_value, hU]
    simp only [value, Int.cast_mul]
    exact mul_div_mul_left _ _ (Int.cast_pos.mpr hW).ne'

end Kasumi.Impact.Envelope.Receipt
#print axioms Kasumi.Impact.Envelope.Receipt.value_sub
#print axioms Kasumi.Impact.Envelope.Receipt.unit_mass
#print axioms Kasumi.Impact.Envelope.Receipt.weighted_value
#print axioms Kasumi.Impact.Envelope.Receipt.weighted_nonpos
#print axioms Kasumi.Impact.Envelope.Receipt.weights
