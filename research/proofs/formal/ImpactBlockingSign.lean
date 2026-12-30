import ImpactBlockingReceipt
import ImpactBlockingLinear

/-! The width certificate can be used unchanged in the independent integer
contradiction test precisely in the nonpositive branch, including tangencies. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking
open Quadratic Set

open Receipt

variable {n : ℕ} {D t p q : ℤ} {data : List Receipt.Row} {l r : Fin data.length}

theorem rejection {c : Certificate data.length} (h : check D t p q data l r c = true) :
    Surd.contradictionTest D t p q data l r c.support = true ↔ c.point.U ≤ 0 := by
  letI : Nonempty (Fin data.length) := ⟨l⟩
  obtain ⟨⟨hD,ht,hE⟩,_,hs⟩ := check_iff.mp h
  have hE' : 0 < (c.point.E:ℝ) := Int.cast_pos.mpr hE
  have ht' := value_pos hD ht
  have h0 : scoreOf c ≤ 0 ↔ c.point.U ≤ 0 := by
    rw [scoreOf,value,div_le_iff₀ hE',zero_mul,Int.cast_nonpos]
  rw [← h0]
  constructor
  · exact fun htest => not_lt.mp (fun hpos =>
      excludes_strict htest ((decision ht' hs).mpr hpos))
  intro hu
  have href := negative_peak ht' hs hu
  obtain ⟨_,_,hstrict⟩ := baseline (value D t) (table D data r).τ (table D data l).s
    (value D p) (value D q) (table D data)
  have htot : 0 < total (widths D t p q data l r) (multipliers c) := by
    rw [widths,total_eq]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (by positivity)) (mass_neg hs ht' hstrict)
  obtain ⟨hd,hk,he⟩ := packet_model hD t p q data l r (E := 1) (w := multipliers c)
    (a := c.support.a) (b := c.support.b) (c := c.support.c)
    (by simp [multipliers,factors]) (by simp [multipliers,factors]) (by simp [multipliers,factors])
  have hD' : 0 < (D:ℝ) := Int.cast_pos.mpr hD
  have hk' : 0 < (Surd.combine c.support (Surd.encode D t p q data l r)).k := by
    apply (Int.cast_pos (R := ℝ)).mp
    exact hk.symm ▸ (by positivity)
  simp only [Surd.contradictionTest,decide_eq_true_eq]
  refine ⟨hD,ht,(Int.cast_pos (R := ℝ)).mp href.ha,(Int.cast_pos (R := ℝ)).mp href.hb,
    (Int.cast_pos (R := ℝ)).mp href.hc,hd,hk',vertex_test hk' (fun s => ?_)⟩
  exact (he s).trans_le (mul_nonpos_of_nonneg_of_nonpos (by positivity) (href.negative s))

theorem outer_checked (hD : 0 < D) (ht : 0 < t) {m a : ℕ} (hm : 0 < m)
    {keep draw : ℕ → Finset (Fin data.length)}
    (h : Outer.Run (Sample.experiment hD ht p q data l r) m a keep draw) :
    ∃ j < 5, let s := keep j ∪ draw j
      0 < s.card ∧ s.card ≤ 4*a+m ∧ Sample.Supports D t p q data l r (Outer.sites s) := by
  letI : Nonempty (Fin data.length) := ⟨l⟩
  obtain ⟨j,hj,hs⟩ := Outer.five hm h
  let s := keep j ∪ draw j
  have he := Outer.present (F := keep j) hm (h.chosen j)
  have hl := Outer.size_bound hm h j
  have heq : (fun x y : Fin data.length => Classical.propDecidable (x = y)) =
      instDecidableEqFin data.length := Subsingleton.elim _ _
  rw [heq] at he hl hs
  letI : NeZero s.card := ⟨Finset.card_ne_zero.mpr he⟩
  refine ⟨j,hj,Finset.card_pos.mpr he,hl,
    (Sample.stopping hD ht p q data l r (Outer.sites s)).mp ?_⟩
  intro i hi
  have hh := Outer.changed.mpr hi
  simp only [s,hs,Finset.not_mem_empty] at hh

end Kasumi.Impact.Envelope.Blocking
#print axioms Kasumi.Impact.Envelope.Blocking.rejection
#print axioms Kasumi.Impact.Envelope.Blocking.outer_checked
