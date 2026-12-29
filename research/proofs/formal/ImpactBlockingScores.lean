import ImpactBlockingTrial
import ImpactBlockingOver

/-! Encode a width row using the same denominator and the same score as the
positive witness. Only the energy coefficient of a measured pair changes. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking
open Quadratic Set

open Receipt

variable {n : ℕ} {D t p q : ℤ} {data : List Receipt.Row} {l r : Fin data.length}

def widthCode (D t p q : ℤ) (data : List Receipt.Row) (l r : Fin data.length)
    (i : Surd.Cut data.length) : Surd.Coeffs :=
  let z := Surd.clause (Surd.encode D t p q data l r) i
  { z with d := if i.isLeft then -(D^3) else 0 }

theorem width_code (hD : 0 < D) (t p q : ℤ) (data : List Receipt.Row)
    (l r : Fin data.length) (i : Surd.Cut data.length) :
    Surd.Encodes D (widthCode D t p q data l r i) (widths D t p q data l r i) := by
  rcases i with ⟨i,j⟩|b
  · have hl := Surd.encode_sound hD t p q data l r (.inl (i,false))
    have hh := Surd.encode_sound hD t p q data l r (.inl (j,true))
    constructor <;>
      simp only [widthCode,Surd.clause,Sum.elim_inl,Sum.isLeft_inl,if_true,
        Surd.plus,Int.cast_add,Int.cast_neg,Int.cast_pow,hl.e,hl.a,hl.b,hl.k,
        hh.e,hh.a,hh.b,hh.k,widths,width,pairRow,sensor,Bool.false_eq_true,if_false] <;>
      ring
  have hb := Surd.encode_sound hD t p q data l r (.inr b)
  cases b <;> exact hb

variable {w : Trial} {x y : Surd.Coeffs} {z z' : Quadratic.Row}

theorem score_nonneg (hD : 0 < D) (hw : 0 < w.E) (h : Surd.Encodes D x z) :
    0 ≤ score w x ↔ 0 ≤ eval z (value w.E w.U) (prices w) := by
  have h1 : 0 < (D:ℝ) := Int.cast_pos.mpr hD
  have h2 : 0 < (w.E:ℝ) := Int.cast_pos.mpr hw
  rw [← Int.cast_nonneg (R := ℝ),score_real hw h,mul_nonneg_iff_of_pos_left (by positivity)]

theorem score_order (hD : 0 < D) (hw : 0 < w.E)
    (hx : Surd.Encodes D x z) (hy : Surd.Encodes D y z') :
    score w x ≤ score w y ↔
    eval z (value w.E w.U) (prices w) ≤ eval z' (value w.E w.U) (prices w) := by
  have h1 : 0 < (D:ℝ) := Int.cast_pos.mpr hD
  have h2 : 0 < (w.E:ℝ) := Int.cast_pos.mpr hw
  rw [← Int.cast_le (R := ℝ),score_real hw hx,score_real hw hy,
    mul_le_mul_iff_of_pos_left (by positivity)]

theorem score_zero (hD : 0 < D) (hw : 0 < w.E) (h : Surd.Encodes D x z) :
    score w x = 0 ↔ eval z (value w.E w.U) (prices w) = 0 := by
  have h1 : 0 < (D:ℝ) := Int.cast_pos.mpr hD
  have h2 : 0 < (w.E:ℝ) := Int.cast_pos.mpr hw
  rw [← Int.cast_eq_zero (α := ℝ),score_real hw h,mul_eq_zero]
  exact or_iff_right (by positivity)

end Kasumi.Impact.Envelope.Blocking
#print axioms Kasumi.Impact.Envelope.Blocking.width_code
#print axioms Kasumi.Impact.Envelope.Blocking.score_nonneg
#print axioms Kasumi.Impact.Envelope.Blocking.score_order
#print axioms Kasumi.Impact.Envelope.Blocking.score_zero
