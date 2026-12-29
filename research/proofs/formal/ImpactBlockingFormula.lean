import ImpactBlockingCertificate

/-! The affine recovery coefficients need only signed integer dot products.
The intercept and both slopes use one common positive denominator. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking
open Quadratic Set

open Receipt

variable {n : ℕ} {D t p q : ℤ} {data : List Receipt.Row} {l r : Fin data.length}

structure Formula where
  denominator : ℤ
  offset : ℤ
  pressure : ℤ
  temperature : ℤ

def decode (f : Formula) : Predictor :=
  ⟨value f.denominator f.offset,value f.denominator f.pressure,value f.denominator f.temperature⟩

def pairWeight (w : Surd.Obstruction n) :=
  (if w.i.isLeft then w.a else 0)+(if w.j.isLeft then w.b else 0)+(if w.k.isLeft then w.c else 0)

def delta (V : Side (Fin n) → Surd.Coeffs) (π : Surd.Coeffs → ℤ) : Surd.Cut n → ℤ :=
  Sum.elim (fun ij => π (V (.inl (ij.2,true))) - π (V (.inl (ij.1,false)))) (fun _ => 0)

def component (V : Side (Fin n) → Surd.Coeffs) (w : Surd.Obstruction n)
    (π : Surd.Coeffs → ℤ) :=
  w.a*delta V π w.i + w.b*delta V π w.j + w.c*delta V π w.k

def formula (D t p q : ℤ) (data : List Receipt.Row) (l r : Fin data.length)
    (w : Surd.Obstruction data.length) : Formula :=
  let V := Surd.encode D t p q data l r
  ⟨4*D^3*pairWeight w,component V w Surd.Coeffs.e,2*component V w Surd.Coeffs.a,
    2*component V w Surd.Coeffs.b⟩

variable {w : Surd.Obstruction data.length}

theorem weight_real :
    (pairWeight w : ℝ) = -mass (widths D t p q data l r) (factors w) := by
  have h (i : Surd.Cut data.length) (a : ℤ) :
      ((if i.isLeft then a else 0 : ℤ) : ℝ) = -(a:ℝ)*(widths D t p q data l r i).d := by
    rcases i with i|(_|_) <;> simp [widths,width,pairRow,threshold]
  simp only [pairWeight,Int.cast_add,h,mass,factors]
  ring

theorem delta_real {π : Surd.Coeffs → ℤ} {ρ : Quadratic.Row → ℝ} {B : ℝ}
    (h : ∀ i, (π (Surd.encode D t p q data l r i) : ℝ) = B*ρ (sensors D t p q data l r i))
    (i : Surd.Cut data.length) :
    (delta (Surd.encode D t p q data l r) π i : ℝ) =
      B*difference (value D t) (table D data r).τ (table D data l).s (table D data) ρ i := by
  rcases i with ⟨i,j⟩|b
  · simp only [delta,difference,Sum.elim_inl,Int.cast_sub,h,mul_sub]
    rfl
  exact (Int.cast_zero (R := ℝ)).trans (mul_zero B).symm

theorem component_real {π : Surd.Coeffs → ℤ} {ρ : Quadratic.Row → ℝ} {B : ℝ}
    (h : ∀ i, (π (Surd.encode D t p q data l r i) : ℝ) = B*ρ (sensors D t p q data l r i)) :
    (component (Surd.encode D t p q data l r) w π : ℝ) =
      B*weighted (factors w) (difference (value D t) (table D data r).τ (table D data l).s
        (table D data) ρ) := by
  simp only [component,Int.cast_mul,Int.cast_add,delta_real h,weighted,factors]
  ring

theorem formula_correct (hD : 0 < D) (hm : mass (widths D t p q data l r) (factors w) < 0) :
    0 < (formula D t p q data l r w).denominator ∧
    decode (formula D t p q data l r w) =
      predictor (value D t) (table D data r).τ (table D data l).s (value D p)
        (value D q) (table D data) (factors w) := by
  have he := Surd.encode_sound hD t p q data l r
  have h1 := component_real (w := w) (π := Surd.Coeffs.e) (ρ := Quadratic.Row.e)
    (B := 2*(D:ℝ)^3) (D := D) (t := t) (p := p) (q := q) (l := l) (r := r)
    (fun i => (he i).e)
  have h2 := component_real (w := w) (π := Surd.Coeffs.a) (ρ := Quadratic.Row.a)
    (B := (D:ℝ)^3) (D := D) (t := t) (p := p) (q := q) (l := l) (r := r)
    (fun i => (he i).a)
  have h3 := component_real (w := w) (π := Surd.Coeffs.b) (ρ := Quadratic.Row.b)
    (B := (D:ℝ)^3) (D := D) (t := t) (p := p) (q := q) (l := l) (r := r)
    (fun i => (he i).b)
  have hw := weight_real (D := D) (t := t) (p := p) (q := q) (l := l) (r := r) (w := w)
  have hw' : 0 < pairWeight w := Int.cast_pos.mp (hw.symm ▸ neg_pos.mpr hm)
  have hd : 0 < (D:ℝ) := Int.cast_pos.mpr hD
  refine ⟨by unfold formula; dsimp only; positivity,?_⟩
  unfold widths at hw hm
  simp only [decode,formula,predictor,value,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
    h1,h2,h3,hw]
  have heq (x m : ℝ) : 2*(D:ℝ)^3*x/(4*(D:ℝ)^3*(-m)) = x/(-2*m) := by
    rw [show 4*(D:ℝ)^3*(-m) = 2*(D:ℝ)^3*(-2*m) by ring,
      mul_div_mul_left _ _ (by positivity)]
  congr 1
  · exact heq _ _
  · rw [← mul_assoc]; exact heq _ _
  rw [← mul_assoc]; exact heq _ _

end Kasumi.Impact.Envelope.Blocking
#print axioms Kasumi.Impact.Envelope.Blocking.weight_real
#print axioms Kasumi.Impact.Envelope.Blocking.delta_real
#print axioms Kasumi.Impact.Envelope.Blocking.component_real
#print axioms Kasumi.Impact.Envelope.Blocking.formula_correct
