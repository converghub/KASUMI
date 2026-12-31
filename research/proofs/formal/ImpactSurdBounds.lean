import ImpactSurd
import ImpactCappedCheck
import ImpactEnvelopeJoint

/-! Join exact arithmetic witnesses, using a rational between possibly unrelated radicals. -/
namespace Kasumi.Impact.Envelope.Surd
open Radical

variable {n : ℕ}

def compareMiddle (a b : Witness n) (m e : ℤ) : Bool :=
  decide (0 < e ∧ 0 < a.E ∧ 0 < b.E) &&
    pos a.d (sub (whole (m*a.E)) (scale e a.u)) &&
    pos b.d (sub (scale e b.u) (whole (m*b.E)))

theorem ordered {a b : Witness n} {m e : ℤ} (h : compareMiddle a b m e = true) :
    energy a < energy b := by
  simp only [compareMiddle,Bool.and_eq_true,decide_eq_true_eq,pos_iff,lift_sub,
    lift_whole,lift_scale,Int.cast_mul] at h
  obtain ⟨⟨⟨he,ha,hb⟩,hl⟩,hh⟩ := h
  have h1 : 0 < (e : ℝ) := Int.cast_pos.mpr he
  have h2 : 0 < (a.E : ℝ) := Int.cast_pos.mpr ha
  have h3 : 0 < (b.E : ℝ) := Int.cast_pos.mpr hb
  exact lt_trans ((div_lt_div_iff₀ h2 h1).mpr (by linarith only [hl] :
    lift a.d a.u * e < (m:ℝ)*a.E)) ((div_lt_div_iff₀ h1 h3).mpr (by linarith only [hh]))

variable {D t p q m e : ℤ} {data : List Receipt.Row} {l r : Fin data.length}
variable {a b : Witness data.length}

theorem certified (hc : CappedCheck.check D t data = true)
    (hu : CappedCheck.hidden data l r = true)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hl : check D t p q data l r a true = true)
    (hh : check D t p q data l r b false = true)
    (hm : compareMiddle a b m e = true) :
    let A := Receipt.table D data
    let t' := Receipt.value D t
    let p' := Receipt.value D p
    let q' := Receipt.value D q
    Range A l r (Quadratic.screened t' (target A l r) p' q') (energy a) (energy b) := by
  obtain ⟨ht,ha⟩ := CappedCheck.sound hc
  have hd : 0 < D := by
    have hx := hl
    rw [check,Bool.and_eq_true,Bool.and_eq_true] at hx
    exact (of_decide_eq_true hx.1.1).1
  obtain ⟨h1,h2⟩ := sound hl
  obtain ⟨h3,h4⟩ := sound hh
  exact range_screened ht (Receipt.value_nonneg hd hp) (Receipt.value_nonneg hd hq)
    ha (CappedCheck.away hd hu) (Quadratic.between ht (ordered hm) h1 h3 h2 h4)

end Kasumi.Impact.Envelope.Surd
#print axioms Kasumi.Impact.Envelope.Surd.ordered
#print axioms Kasumi.Impact.Envelope.Surd.certified
