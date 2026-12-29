import ImpactBlockingFormula

/-! From a checked integer width ticket to the optimal heat estimator.
Its input is the exact pressure and temperature at the fixed hidden state.
The independent variables of the caloric law and the shock data are fixed. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking
open Quadratic Set

open Receipt

variable {n : ℕ} {D t p q : ℤ} {data : List Receipt.Row} {l r : Fin data.length}

variable {c : Certificate data.length}

def heatEstimator (D t p q : ℤ) (data : List Receipt.Row) (l r : Fin data.length)
    (c : Certificate data.length) : Predictor :=
  transform (-1) (table D data r).U (decode (formula D t p q data l r c.support))

theorem coefficient_identity (h : check D t p q data l r c = true) :
    0 < (formula D t p q data l r c.support).denominator ∧
    decode (formula D t p q data l r c.support) =
      predictor (value D t) (table D data r).τ (table D data l).s (value D p)
        (value D q) (table D data) (multipliers c) := by
  letI : Nonempty (Fin data.length) := ⟨l⟩
  obtain ⟨⟨hD,ht,_⟩,_,hs⟩ := check_iff.mp h
  obtain ⟨_,_,he⟩ := baseline (value D t) (table D data r).τ (table D data l).s
    (value D p) (value D q) (table D data)
  exact formula_correct hD (mass_neg hs (value_pos hD ht) he)

theorem positive_iff (ha : CappedCheck.check D t data = true)
    (hu : CappedCheck.hidden data l r = true) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : check D t p q data l r c = true) :
    (∃ F, screened (value D t) (target (table D data) l r) (value D p) (value D q) F ∧
      Reads (table D data) F) ↔ 0 < c.point.U := by
  letI : Nonempty (Fin data.length) := ⟨l⟩
  obtain ⟨⟨hD,ht,hE⟩,_,hs⟩ := check_iff.mp h
  have hE' : 0 < (c.point.E:ℝ) := Int.cast_pos.mpr hE
  have he := not_congr (table_problem ha hu hp hq)
  rw [NoChart,not_not,not_not] at he
  rw [he,sensors,decision (value_pos hD ht) hs,scoreOf,value,
    div_pos_iff_of_pos_right hE',Int.cast_pos]

theorem report (ha : CappedCheck.check D t data = true)
    (hu : CappedCheck.hidden data l r = true) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : check D t p q data l r c = true) (hc : 0 < c.point.U) :
    let A := table D data
    let t' := value D t
    let p' := value D p
    let q' := value D q
    let g := heatEstimator D t p q data l r c
    let radius := scoreOf c / 2
    0 < radius ∧ HeatRisk t' p' q' A l r (predict g) radius ∧
      ∀ B, (∃ f, HeatRisk t' p' q' A l r f B) ↔ radius ≤ B := by
  letI : Nonempty (Fin data.length) := ⟨l⟩
  obtain ⟨⟨hD,_,hE⟩,_,hs⟩ := check_iff.mp h
  obtain ⟨ht,ha'⟩ := CappedCheck.sound ha
  have hn := CappedCheck.away hD hu
  have he : 0 < scoreOf c := value_pos hE hc
  refine ⟨half_pos he,?_,fun _ => heat_minimax ht (value_nonneg hD hp)
    (value_nonneg hD hq) ha' hn hs he⟩
  rw [heat_to_affine,heatEstimator,(coefficient_identity h).2]
  have hb := affine_upper ht hs hn
  simpa only [abs_neg,abs_one,one_mul] using transfer (-1) (table D data r).U hb

end Kasumi.Impact.Envelope.Blocking
#print axioms Kasumi.Impact.Envelope.Blocking.coefficient_identity
#print axioms Kasumi.Impact.Envelope.Blocking.positive_iff
#print axioms Kasumi.Impact.Envelope.Blocking.report
