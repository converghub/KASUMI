import ImpactRadical
import ImpactQuadraticThreshold
import ImpactReceipt

/-! Clear denominators in each measured constraint and in both coordinate bounds.
The constant term has scale 2 D³. All other coefficients have scale D³. -/
namespace Kasumi.Impact.Envelope.Surd

structure Coeffs where
  e : ℤ
  d : ℤ
  a : ℤ
  b : ℤ
  k : ℤ

def probe (D t τ s : ℤ) (x : Receipt.Row) (upper : Bool) : Coeffs :=
  let q := t * (x.P*x.P + x.T*x.T)
  if upper then
    ⟨2*D*D*x.U - q, -(D^3), D*(t*x.P + D*(x.τ-τ)), D*(t*x.T + D*(s-x.s)), D*D*t⟩
  else
    ⟨-2*D*Receipt.plane D x τ s - q, D^3, D*t*x.P, D*t*x.T, D*D*t⟩

def axis (D p q : ℤ) (i : Bool) : Coeffs :=
  if i then ⟨-2*D^2*q,0,0,D^3,0⟩ else ⟨-2*D^2*p,0,D^3,0,0⟩

def encode (D t p q : ℤ) (rows : List Receipt.Row) (l r : Fin rows.length) :
    Quadratic.Side (Fin rows.length) → Coeffs :=
  Sum.elim (fun z => probe D t (rows.get r).τ (rows.get l).s (rows.get z.1) z.2) (axis D p q)

structure Encodes (D : ℤ) (v : Coeffs) (z : Quadratic.Row) : Prop where
  e : (v.e : ℝ) = 2 * (D : ℝ)^3 * z.e
  d : (v.d : ℝ) = (D : ℝ)^3 * z.d
  a : (v.a : ℝ) = (D : ℝ)^3 * z.a
  b : (v.b : ℝ) = (D : ℝ)^3 * z.b
  k : (v.k : ℝ) = (D : ℝ)^3 * z.k

variable {D : ℤ}

theorem probe_sound (hD : 0 < D) (t τ s : ℤ) (x : Receipt.Row) (i : Bool) :
    Encodes D (probe D t τ s x i)
      ((if i then Quadratic.upper else Quadratic.lower)
        (Receipt.value D t) (Receipt.value D τ) (Receipt.value D s) (Receipt.reading D x)) := by
  have h : 0 < (D : ℝ) := Int.cast_pos.mpr hD
  cases i <;> constructor <;>
    simp [probe, Quadratic.lower, Quadratic.upper, Receipt.plane, supportPlane,
      Receipt.reading, Receipt.value] <;> field_simp <;> ring

theorem axis_sound (hD : 0 < D) (p q : ℤ) (i : Bool) :
    Encodes D (axis D p q i)
      (Quadratic.threshold (Receipt.value D p) (Receipt.value D q) i) := by
  have h : 0 < (D : ℝ) := Int.cast_pos.mpr hD
  cases i <;> constructor <;> simp [axis,Quadratic.threshold,Receipt.value] <;>
    field_simp <;> ring

theorem encode_sound (hD : 0 < D) (t p q : ℤ) (rows : List Receipt.Row) (l r : Fin rows.length)
    (i : Quadratic.Side (Fin rows.length)) :
    Encodes D (encode D t p q rows l r i) (Quadratic.sensor (Receipt.value D t)
      (Receipt.table D rows r).τ (Receipt.table D rows l).s (Receipt.value D p) (Receipt.value D q)
      (Receipt.table D rows) i) := by
  rcases i with ⟨j, _|_⟩ | i
  · exact probe_sound hD t (rows.get r).τ (rows.get l).s (rows.get j) false
  · exact probe_sound hD t (rows.get r).τ (rows.get l).s (rows.get j) true
  · exact axis_sound hD p q i

end Kasumi.Impact.Envelope.Surd
#print axioms Kasumi.Impact.Envelope.Surd.probe_sound
#print axioms Kasumi.Impact.Envelope.Surd.axis_sound
#print axioms Kasumi.Impact.Envelope.Surd.encode_sound
