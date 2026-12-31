import ImpactBlockingInteger

/-! A positive answer also has a small integer certificate. A denominator and
three signed numerators suffice. Checking requires a single scan of the rows. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking
open Quadratic Set

open Receipt

variable {n : ℕ} {D t p q : ℤ} {data : List Receipt.Row} {l r : Fin data.length}

structure Trial where
  E : ℤ
  U : ℤ
  P : ℤ
  T : ℤ

def prices (w : Trial) : Quote := (value w.E w.P,value w.E w.T)

def score (w : Trial) (x : Surd.Coeffs) : ℤ :=
  x.e*w.E*w.E+2*w.E*(x.d*w.U+x.a*w.P+x.b*w.T)-x.k*(w.P*w.P+w.T*w.T)

def passes (w : Trial) (x : Surd.Coeffs) : Bool := decide (0 < score w x)

def accepts (D t p q : ℤ) (data : List Receipt.Row) (l r : Fin data.length) (w : Trial) : Bool :=
  decide (0 < D ∧ 0 < t ∧ 0 < w.E) &&
  (data.all fun x =>
    let z := Surd.probe D t (data.get r).τ (data.get l).s x
    passes w (z false) && passes w (z true)) &&
  passes w (Surd.axis D p q false) && passes w (Surd.axis D p q true)

variable {w : Trial}

theorem score_real {x : Surd.Coeffs} {z : Quadratic.Row} (hw : 0 < w.E)
    (h : Surd.Encodes D x z) :
    (score w x : ℝ) = 2*(D:ℝ)^3*w.E^2 * eval z (value w.E w.U) (prices w) := by
  have h2 : 0 < (w.E:ℝ) := Int.cast_pos.mpr hw
  simp only [score,eval,normSq,prices,value,Int.cast_add,Int.cast_sub,Int.cast_mul,
    Int.cast_ofNat,h.e,h.d,h.a,h.b,h.k]
  field_simp
  ring

theorem passes_iff {x : Surd.Coeffs} {z : Quadratic.Row} (hD : 0 < D)
    (hw : 0 < w.E) (h : Surd.Encodes D x z) :
    passes w x = true ↔ 0 < eval z (value w.E w.U) (prices w) := by
  have h1 : 0 < (D:ℝ) := Int.cast_pos.mpr hD
  have h2 : 0 < (w.E:ℝ) := Int.cast_pos.mpr hw
  rw [passes,decide_eq_true_eq,← Int.cast_pos (R := ℝ),score_real hw h,
    mul_pos_iff_of_pos_left (by positivity)]

theorem scan (hD : 0 < D) (ht : 0 < t) (hw : 0 < w.E) :
    accepts D t p q data l r w = true ↔
      ∀ i, 0 < eval (sensors D t p q data l r i) (value w.E w.U) (prices w) := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  have he (i) := passes_iff hD hw (Surd.encode_sound hD t p q data l r i)
  constructor
  · intro h i
    apply (he i).mp
    rcases i with ⟨i,_|_⟩|(_|_)
    · exact (h.1.1.2 _ (data.get_mem i)).1
    · exact (h.1.1.2 _ (data.get_mem i)).2
    · exact h.1.2
    exact h.2
  intro h
  have H (i) := (he i).mpr (h i)
  refine ⟨⟨⟨⟨hD,ht,hw⟩,?_⟩,H (.inr false)⟩,H (.inr true)⟩
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
  exact ⟨H (.inl (i,false)),H (.inl (i,true))⟩

theorem certifies_strict (h : accepts D t p q data l r w = true) :
    Strict (sensors D t p q data l r) (value w.E w.U) := by
  have h' := h
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h'
  obtain ⟨hD,ht,hw⟩ := h'.1.1.1
  exact ⟨_,(scan hD ht hw).mp h⟩

theorem accepts_iff (hD : 0 < D) (ht : 0 < t) :
    (∃ w, accepts D t p q data l r w = true) ↔ ∃ v, Strict (sensors D t p q data l r) v := by
  letI : Nonempty (Fin data.length) := ⟨l⟩
  refine ⟨fun ⟨_,h⟩ => ⟨_,certifies_strict h⟩,fun he => ?_⟩
  obtain ⟨v,s,hv,hs,h⟩ := interior_over (input_in D t p q data l r) (value_pos hD ht) he
  obtain ⟨E,a,b,c,hE,ha,hb,hc⟩ := common_denominator hv hs.1 hs.2
  refine ⟨⟨E,a,b,c⟩,(scan hD ht hE).mpr ?_⟩
  have hE' : 0 < (E:ℝ) := Int.cast_pos.mpr hE
  simp only [prices,value,ha,hb,hc,mul_div_cancel_left₀ _ hE'.ne',Prod.mk.eta]
  exact h

theorem integer_alternative (hD : 0 < D) (ht : 0 < t) :
    (∃ w, accepts D t p q data l r w = true) ↔
    ¬ ∃ z, Surd.contradictionTest D t p q data l r z = true := by
  rw [accepts_iff hD ht,contradiction_iff hD ht,not_not]

theorem admission (ha : CappedCheck.check D t data = true)
    (hu : CappedCheck.hidden data l r = true) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (∃ w, accepts D t p q data l r w = true) ↔
    ∃ F, screened (value D t) (target (table D data) l r) (value D p) (value D q) F ∧
      Reads (table D data) F := by
  have hh := complete ha hu hp hq
  rw [CappedCheck.check,Bool.and_eq_true,Bool.and_eq_true] at ha
  obtain ⟨hD,ht⟩ := of_decide_eq_true ha.1.1
  rw [integer_alternative hD ht,hh,not_not]

end Kasumi.Impact.Envelope.Blocking
#print axioms Kasumi.Impact.Envelope.Blocking.score_real
#print axioms Kasumi.Impact.Envelope.Blocking.passes_iff
#print axioms Kasumi.Impact.Envelope.Blocking.scan
#print axioms Kasumi.Impact.Envelope.Blocking.certifies_strict
#print axioms Kasumi.Impact.Envelope.Blocking.accepts_iff
#print axioms Kasumi.Impact.Envelope.Blocking.integer_alternative
#print axioms Kasumi.Impact.Envelope.Blocking.admission
