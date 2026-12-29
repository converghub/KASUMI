import ImpactEnvelopeFloorTicket
import ImpactReceiptReport

/-! Integer dual for extra pressure and temperature readings without a curvature prior. -/
namespace Kasumi.Impact.Envelope.Receipt

def checkFloor (d p q : ℤ) (rows : List Row) (l r : Fin rows.length) (b : Witness rows.length) :
    Bool :=
  let τ := (rows.get r).τ
  let s := (rows.get l).s
  let a := fun i => rows.get (b.index i)
  decide (0 < d ∧ 0 ≤ p ∧ p ≤ b.P ∧ 0 ≤ q ∧ q ≤ b.T ∧
    plane d (rows.get b.base) τ s = b.L*d) &&
    rows.all (checkProbe d τ s b) &&
    decide (0 < b.W ∧ (∀ i, 0 ≤ b.w i) ∧ sumThree b.w = b.W ∧
      weighted b.w (fun i => (a i).τ - τ) ≤ 0 ∧
      weighted b.w (fun i => s - (a i).s) ≤ 0 ∧
      weighted b.w (fun i => ceiling d (a i) τ s p q) = b.W * (b.H*d))

variable {d p q : ℤ} {rows : List Row} {l r i : Fin rows.length} {b : Witness rows.length}

theorem floor_checked (hv : Valid (table d rows)) (h : checkFloor d p q rows l r b = true) :
    let A := table d rows
    FloorTicket A (A r).τ (A l).s (value d p) (value d q)
      (value d b.L) (value d b.H) (ticket d b) := by
  simp only [checkFloor,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hd,hp,hP,hq,hT,he⟩,hb⟩,hW,hw,hm,hτ,hs,hU⟩ := h
  have hp' := fun j : Fin rows.length => of_decide_eq_true (hb _ (rows.get_mem j))
  refine ⟨hv, (hv.1 r).1, ?_, ?_, ?_,
    ⟨value_nonneg hd hp,value_le hd hP⟩,⟨value_nonneg hd hq,value_le hd hT⟩, ?_,
    ⟨fun j => value_nonneg hW (hw j),unit_mass hW hm,?_,?_⟩,?_⟩
  · rintro ⟨j,hj⟩
    rcases (hp' j).1 with hn | hn
    · exact value_ne hd hn (congrArg (fun x : Plane => x 0) hj)
    exact value_ne hd hn (congrArg (fun x : Plane => x 1) hj)
  · intro j
    change supportPlane (reading d (rows.get j)) (value d (rows.get r).τ)
      (value d (rows.get l).s) ≤ value d b.L
    rw [plane_value hd, value_scale hd b.L]
    exact value_le (mul_pos hd hd) (hp' j).2.1
  · change supportPlane (reading d (rows.get b.base)) (value d (rows.get r).τ)
      (value d (rows.get l).s) = value d b.L
    rw [plane_value hd, value_scale hd b.L, he]
  · intro j
    simp only [table,reading,ticket,adjusted]
    rw [ceiling_value hd, value_scale hd b.H]
    exact value_le (mul_pos hd hd) (hp' j).2.2
  · simp only [Function.comp_apply,site,fst,ticket,table,reading,value_sub]
    exact weighted_nonpos hW hd hτ
  · simp only [Function.comp_apply,site,snd,ticket,table,reading,value_sub]
    exact weighted_nonpos hW hd hs
  simp only [ticket,table,reading,adjusted,ceiling_value hd]
  rw [weighted_value,hU,value_scale hd b.H]
  simp only [value,Int.cast_mul]
  exact mul_div_mul_left _ _ (Int.cast_pos.mpr hW).ne'

theorem floor_seen (hd : 0 < d) (ha : checkTable d rows = true)
    (hi : checkKnown rows l r i = true) (hc : clears rows i p q = true) :
    let A := table d rows
    Range A l r (AboveFloor (target A l r) (value d p) (value d q)) (A i).U (A i).U := by
  dsimp only
  letI : Nonempty (Fin rows.length) := ⟨i⟩
  obtain ⟨G,hG,hg⟩ := fill_table (valid ha)
  have hx := known (d := d) hi
  obtain ⟨hp,hq⟩ := of_decide_eq_true hc
  refine range_measured hx ⟨G,⟨fun y _ => hG y,?_,?_⟩,hg⟩
  · rw [hx,(reads_pressure hg i).1]
    exact value_lt hd hp
  rw [hx,(reads_pressure hg i).2]
  exact value_lt hd hq

theorem floor_reject (hd : 0 < d) (hi : checkKnown rows l r i = true)
    (hc : clears rows i p q = false) :
    let A := table d rows
    ¬ ∃ F, AboveFloor (target A l r) (value d p) (value d q) F ∧ Reads A F := by
  dsimp only
  rintro ⟨F,⟨_,hP,hT⟩,hr⟩
  exact forbidden hd hi hc F hP hT hr

end Kasumi.Impact.Envelope.Receipt
#print axioms Kasumi.Impact.Envelope.Receipt.floor_checked
#print axioms Kasumi.Impact.Envelope.Receipt.floor_seen
#print axioms Kasumi.Impact.Envelope.Receipt.floor_reject
