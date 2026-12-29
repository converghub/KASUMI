import ImpactSurdEval

/-! Certificate for an oriented stationary point. The scan visits each row once.
The support may repeat a constraint and may include either coordinate bound. -/
namespace Kasumi.Impact.Envelope.Surd
open Radical

variable {n : ℕ}

def checkRows (D t p q : ℤ) (rows : List Receipt.Row) (l r : Fin rows.length)
    (w : Witness rows.length) : Bool :=
  (rows.all fun x =>
    let f := probe D t (rows.get r).τ (rows.get l).s x
    nonneg w.d (slack w (f false)) && nonneg w.d (slack w (f true))) &&
    nonneg w.d (slack w (axis D p q false)) && nonneg w.d (slack w (axis D p q true))

def checkSupport (w : Witness n) (V : Quadratic.Side (Fin n) → Coeffs) (lower : Bool) : Bool :=
  (pos w.d w.a && pos w.d w.b && pos w.d w.c) &&
    (zero w.d (slack w (V w.i)) && zero w.d (slack w (V w.j)) && zero w.d (slack w (V w.k))) &&
    (zero w.d (moment w V (dx w)) && zero w.d (moment w V (dy w))) &&
    (if lower then pos w.d (moment w V (du w)) else pos w.d (neg (moment w V (du w))))

def check (D t p q : ℤ) (rows : List Receipt.Row) (l r : Fin rows.length)
    (w : Witness rows.length) (lower : Bool) : Bool :=
  decide (0 < D ∧ 0 < t ∧ 0 < w.E) && checkRows D t p q rows l r w &&
    checkSupport w (encode D t p q rows l r) lower

variable {D t p q : ℤ} {rows : List Receipt.Row} {l r : Fin rows.length} {lower : Bool}

theorem all_slacks {w : Witness rows.length} (h : checkRows D t p q rows l r w = true) :
    ∀ i, nonneg w.d (slack w (encode D t p q rows l r i)) = true := by
  simp only [checkRows, Bool.and_eq_true, List.all_eq_true] at h
  rintro (⟨i, _|_⟩ | (_|_))
  · exact (h.1.1 _ (rows.get_mem i)).1
  · exact (h.1.1 _ (rows.get_mem i)).2
  · exact h.1.2
  · exact h.2

theorem support_sound {w : Witness n} {V : Quadratic.Side (Fin n) → Coeffs}
    {Z : Quadratic.Side (Fin n) → Quadratic.Row}
    (hD : 0 < D) (hE : 0 < w.E) (hz : ∀ i, Encodes D (V i) (Z i))
    (hall : ∀ i, nonneg w.d (slack w (V i)) = true) (h : checkSupport w V lower = true) :
    Quadratic.Stationary Z (energy w) (quote w) (weights w) ∧
      (if lower then 0 < Quadratic.mass Z (weights w) else Quadratic.mass Z (weights w) < 0) := by
  have hd : 0 < (D : ℝ) := Int.cast_pos.mpr hD
  have he : 0 < (w.E : ℝ) := Int.cast_pos.mpr hE
  have hs : 0 < 2 * (D : ℝ)^3 * (w.E : ℝ)^2 := by positivity
  have hm : 0 < (D : ℝ)^3 * (w.E : ℝ)^2 := by positivity
  simp only [checkSupport, Bool.and_eq_true, pos_iff, zero_iff, and_assoc] at h
  obtain ⟨ha,hb,hc,hi,hj,hk,hx,hy,hsign⟩ := h
  have active (i) (h0 : lift w.d (slack w (V i)) = 0) :
      Quadratic.eval (Z i) (energy w) (quote w) = 0 := by
    rw [lift_slack hE (hz i)] at h0
    exact (mul_eq_zero.mp h0).resolve_left hs.ne'
  refine ⟨⟨?_,div_pos ha he,div_pos hb he,div_pos hc he,active _ hi,active _ hj,active _ hk,
    ?_,?_⟩,?_⟩
  · intro i
    have hi' := hall i
    rw [nonneg_iff, lift_slack hE (hz i), mul_nonneg_iff_of_pos_left hs] at hi'
    exact hi'
  · rw [lift_moment hE hz (dx w) (fun z => Quadratic.gx z (quote w)) (lift_dx hE)] at hx
    exact (mul_eq_zero.mp hx).resolve_left hm.ne'
  · rw [lift_moment hE hz (dy w) (fun z => Quadratic.gy z (quote w)) (lift_dy hE)] at hy
    exact (mul_eq_zero.mp hy).resolve_left hm.ne'
  · have hu := lift_moment hE hz (du w) Quadratic.Row.d (lift_du w)
    cases lower <;>
      simpa only [Bool.false_eq_true, if_false, if_true, pos_iff, lift_neg, hu, ← mul_neg,
        mul_pos_iff_of_pos_left hm, neg_pos, Quadratic.mass] using hsign

theorem sound {D t p q : ℤ} {rows : List Receipt.Row} {l r : Fin rows.length}
    {w : Witness rows.length} {lower : Bool} (h : check D t p q rows l r w lower = true) :
    Quadratic.Stationary (Quadratic.sensor (Receipt.value D t) (Receipt.table D rows r).τ
      (Receipt.table D rows l).s (Receipt.value D p) (Receipt.value D q) (Receipt.table D rows)) (energy w) (quote w) (weights w) ∧
    (if lower then 0 < Quadratic.mass (Quadratic.sensor (Receipt.value D t)
      (Receipt.table D rows r).τ (Receipt.table D rows l).s (Receipt.value D p) (Receipt.value D q) (Receipt.table D rows)) (weights w)
     else Quadratic.mass (Quadratic.sensor (Receipt.value D t)
      (Receipt.table D rows r).τ (Receipt.table D rows l).s (Receipt.value D p) (Receipt.value D q) (Receipt.table D rows)) (weights w) < 0) := by
  rw [check, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨hD,_,hE⟩ := of_decide_eq_true h.1.1
  exact support_sound hD hE (encode_sound hD t p q rows l r) (all_slacks h.1.2) h.2

end Kasumi.Impact.Envelope.Surd
#print axioms Kasumi.Impact.Envelope.Surd.all_slacks
#print axioms Kasumi.Impact.Envelope.Surd.support_sound
#print axioms Kasumi.Impact.Envelope.Surd.sound
