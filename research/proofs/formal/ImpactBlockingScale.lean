import ImpactBlockingInterior
import ImpactSurdObstruction

/-! Integer data and a single positive scale for three rational unknowns. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking
open Quadratic Set

open Receipt

variable {n : ℕ} {D t p q : ℤ} {data : List Receipt.Row} {l r : Fin data.length}

theorem common_denominator {x y z : ℝ}
    (hx : x ∈ rationals) (hy : y ∈ rationals) (hz : z ∈ rationals) :
    ∃ E a b c : ℤ, 0 < E ∧ (a:ℝ) = E*x ∧ (b:ℝ) = E*y ∧ (c:ℝ) = E*z := by
  obtain ⟨x,rfl⟩ := rational_iff.mp hx
  obtain ⟨y,rfl⟩ := rational_iff.mp hy
  obtain ⟨z,rfl⟩ := rational_iff.mp hz
  have hx := x.den_pos
  have hy := y.den_pos
  have hz := z.den_pos
  refine ⟨(x.den:ℤ)*y.den*z.den,x.num*y.den*z.den,y.num*x.den*z.den,z.num*x.den*y.den,
    by positivity,?_,?_,?_⟩ <;>
    simp only [Rat.cast_def,Int.cast_mul,Int.cast_natCast] <;> field_simp <;> ring

theorem value_in (D v : ℤ) : value D v ∈ rationals :=
  rationals.div_mem (rationals.intCast_mem _) (rationals.intCast_mem _)

theorem reading_in (D : ℤ) (data : List Receipt.Row) (i : Fin data.length) :
    readOver rationals (table D data i) :=
  ⟨value_in _ _,value_in _ _,value_in _ _,value_in _ _,value_in _ _⟩

def sensors (D t p q : ℤ) (data : List Receipt.Row) (l r : Fin data.length) :=
  sensor (value D t) (table D data r).τ (table D data l).s (value D p) (value D q)
    (table D data)

def widths (D t p q : ℤ) (data : List Receipt.Row) (l r : Fin data.length) :=
  width (value D t) (table D data r).τ (table D data l).s (value D p) (value D q)
    (table D data)

theorem input_in (D t p q : ℤ) (data : List Receipt.Row) (l r : Fin data.length) :
    Input rationals (value D t) (table D data r).τ (table D data l).s (value D p)
      (value D q) (table D data) :=
  ⟨value_in _ _,value_in _ _,value_in _ _,value_in _ _,value_in _ _,reading_in _ _⟩

def NoChart (D t p q : ℤ) (data : List Receipt.Row) (l r : Fin data.length) :=
  ¬ ∃ F, screened (value D t) (target (table D data) l r) (value D p) (value D q) F ∧
    Reads (table D data) F

theorem table_problem (ha : CappedCheck.check D t data = true)
    (hu : CappedCheck.hidden data l r = true) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    NoChart D t p q data l r ↔ ¬ ∃ v, Strict (sensors D t p q data l r) v := by
  obtain ⟨ht,h⟩ := CappedCheck.sound ha
  rw [CappedCheck.check,Bool.and_eq_true,Bool.and_eq_true] at ha
  have hD : 0 < D := (of_decide_eq_true ha.1.1).1
  letI : Nonempty (Fin data.length) := ⟨l⟩
  exact not_congr (realization (τ := (table D data r).τ) (σ := (table D data l).s)
    ht (value_nonneg hD hp) (value_nonneg hD hq) h (CappedCheck.away hD hu))

end Kasumi.Impact.Envelope.Blocking
#print axioms Kasumi.Impact.Envelope.Blocking.common_denominator
#print axioms Kasumi.Impact.Envelope.Blocking.value_in
#print axioms Kasumi.Impact.Envelope.Blocking.reading_in
#print axioms Kasumi.Impact.Envelope.Blocking.input_in
#print axioms Kasumi.Impact.Envelope.Blocking.table_problem
