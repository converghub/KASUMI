import ImpactBlockingLift

/-! Completeness of the integer contradiction checker. No finite precision assumption,
strict feasibility premise, or bound on the denominator enters the alternative. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking
open Quadratic Set

open Receipt

variable {n : ℕ} {D t p q : ℤ} {data : List Receipt.Row} {l r : Fin data.length}

theorem scaled_exclusion (hD : 0 < D) (ht : 0 < t)
    {w : Weights (Surd.Cut data.length)} (h : Refutes (widths D t p q data l r) w)
    (htot : 0 < total (widths D t p q data l r) w) (hw : weightOver rationals w) :
    ∃ a b c, Surd.contradictionTest D t p q data l r (packet w a b c) = true := by
  obtain ⟨E,a,b,c,hE,ha,hb,hc⟩ := common_denominator hw.1 hw.2.1 hw.2.2
  obtain ⟨hd,hk,he⟩ := packet_model hD t p q data l r ha hb hc
  have hE' : 0 < (E:ℝ) := Int.cast_pos.mpr hE
  have hD' : 0 < (D:ℝ) := Int.cast_pos.mpr hD
  have ha' : 0 < a := Int.cast_pos.mp (ha.symm ▸ mul_pos hE' h.ha)
  have hb' : 0 < b := Int.cast_pos.mp (hb.symm ▸ mul_pos hE' h.hb)
  have hc' : 0 < c := Int.cast_pos.mp (hc.symm ▸ mul_pos hE' h.hc)
  have hk' : 0 < (Surd.combine (packet w a b c) (Surd.encode D t p q data l r)).k := by
    apply (Int.cast_pos (R := ℝ)).mp
    rw [hk]
    positivity
  refine ⟨a,b,c,?_⟩
  simp only [Surd.contradictionTest,decide_eq_true_eq]
  exact ⟨hD,ht,ha',hb',hc',hd,hk',vertex_test hk' (fun s => by
    rw [he]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (h.negative s))⟩

theorem excludes_strict {w : Surd.Obstruction data.length}
    (htest : Surd.contradictionTest D t p q data l r w = true) :
    ¬ ∃ v, Strict (sensors D t p q data l r) v := by
  simp only [Surd.contradictionTest,decide_eq_true_eq] at htest
  obtain ⟨hD,_,ha,hb,hc,hd,hk,he⟩ := htest
  letI : Nonempty (Fin data.length) := ⟨l⟩
  intro h
  obtain ⟨s,hs⟩ := reduce.mp (show ∃ v, Strict (sensors D t p q data l r) v from h)
  have hd' : 0 < (D:ℝ) := Int.cast_pos.mpr hD
  have hpos (i : Surd.Cut data.length) :
      0 < Surd.polynomial (Surd.clause (Surd.encode D t p q data l r) i) 0 s := by
    rw [(clause_model hD t p q data l r i).2.2]
    exact mul_pos (by positivity) (hs i)
  exact Surd.excluded hd hk he (Surd.plus_pos
    (Surd.plus_pos (Surd.times_pos ha (hpos w.i)) (Surd.times_pos hb (hpos w.j)))
    (Surd.times_pos hc (hpos w.k)))

theorem contradiction_iff (hD : 0 < D) (ht : 0 < t) :
    (∃ z, Surd.contradictionTest D t p q data l r z = true) ↔
    ¬ ∃ v, Strict (sensors D t p q data l r) v := by
  letI : Nonempty (Fin data.length) := ⟨l⟩
  refine ⟨fun ⟨_,h⟩ => excludes_strict h,fun hn => ?_⟩
  obtain ⟨w,h,htot,hw⟩ := (obstruction_over (input_in D t p q data l r)
    (value_pos hD ht)).mp hn
  obtain ⟨a,b,c,hc⟩ := scaled_exclusion hD ht h htot hw
  exact ⟨_,hc⟩

theorem complete (ha : CappedCheck.check D t data = true)
    (hu : CappedCheck.hidden data l r = true) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (∃ z, Surd.contradictionTest D t p q data l r z = true) ↔
    ¬ ∃ F, screened (value D t) (target (table D data) l r) (value D p) (value D q) F ∧
      Reads (table D data) F := by
  have hh := table_problem ha hu hp hq
  rw [CappedCheck.check,Bool.and_eq_true,Bool.and_eq_true] at ha
  obtain ⟨hD,ht⟩ := of_decide_eq_true ha.1.1
  exact (contradiction_iff hD ht).trans hh.symm

end Kasumi.Impact.Envelope.Blocking
#print axioms Kasumi.Impact.Envelope.Blocking.scaled_exclusion
#print axioms Kasumi.Impact.Envelope.Blocking.excludes_strict
#print axioms Kasumi.Impact.Envelope.Blocking.contradiction_iff
#print axioms Kasumi.Impact.Envelope.Blocking.complete
