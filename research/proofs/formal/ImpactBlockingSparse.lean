import ImpactBlockingTrial
import ImpactBlockingCharts

/-! A certificate addressing three pair rows might in principle cite six readings.
On valid hidden-state data it always suffices to cite three distinct readings,
or only two if the two floors are separately possible. The query indices remain fixed. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking
open Quadratic Set

open Receipt

variable {n : ℕ} {D t p q : ℤ} {data : List Receipt.Row} {l r : Fin data.length}

variable {m : ℕ}

def expand (f : Fin m → Fin n) (z : Surd.Obstruction m) : Surd.Obstruction n :=
  ⟨embed f z.i,embed f z.j,embed f z.k,z.a,z.b,z.c⟩

def Small (m : ℕ) (D t p q : ℤ) (data : List Receipt.Row) (l r : Fin data.length) :=
  ∃ f : Fin m → Fin data.length, ∃ z,
    Surd.contradictionTest D t p q data l r (expand f z) = true

theorem small_rejects (hu : CappedCheck.hidden data l r = true)
    (h : Small m D t p q data l r) : NoChart D t p q data l r := by
  obtain ⟨_,_,he⟩ := h
  exact Surd.rejects he hu

theorem small_scaled (hD : 0 < D) (ht : 0 < t)
    {f : Fin m → Fin data.length} {w : Weights (Surd.Cut m)}
    (h : Refutes (widths D t p q data l r) (reindex (embed f) w))
    (htot : 0 < total (widths D t p q data l r) (reindex (embed f) w))
    (hw : weightOver rationals w) : Small m D t p q data l r := by
  obtain ⟨a,b,c,hc⟩ := scaled_exclusion hD ht h htot hw
  exact ⟨f,packet w a b c,hc⟩

theorem sparse_three (ha : CappedCheck.check D t data = true)
    (hu : CappedCheck.hidden data l r = true) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Small 3 D t p q data l r ↔ NoChart D t p q data l r := by
  refine ⟨small_rejects hu,fun hn => ?_⟩
  letI : Nonempty (Fin data.length) := ⟨l⟩
  have hs := (table_problem ha hu hp hq).mp hn
  obtain ⟨ht',hc⟩ := CappedCheck.sound ha
  rw [CappedCheck.check,Bool.and_eq_true,Bool.and_eq_true] at ha
  obtain ⟨hD,ht⟩ := of_decide_eq_true ha.1.1
  obtain ⟨f,w,h,hk,hw⟩ := triple_obstruction (input_in D t p q data l r)
    ht' hc (CappedCheck.away hD hu) hs
  exact small_scaled hD ht h hk hw

theorem sparse_two (ha : CappedCheck.check D t data = true)
    (hu : CappedCheck.hidden data l r = true) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hP : ∃ w, accepts D t p 0 data l r w = true)
    (hT : ∃ w, accepts D t 0 q data l r w = true) :
    Small 2 D t p q data l r ↔ NoChart D t p q data l r := by
  refine ⟨small_rejects hu,fun hn => ?_⟩
  letI : Nonempty (Fin data.length) := ⟨l⟩
  have hs := (table_problem ha hu hp hq).mp hn
  rw [CappedCheck.check,Bool.and_eq_true,Bool.and_eq_true] at ha
  obtain ⟨hD,ht⟩ := of_decide_eq_true ha.1.1
  have h1 := reduce.mp ((accepts_iff hD ht).mp hP)
  have h2 := reduce.mp ((accepts_iff hD ht).mp hT)
  dsimp only [value] at h1 h2
  rw [Int.cast_zero,zero_div] at h1 h2
  obtain ⟨f,w,h,hk,hw⟩ := pair_obstruction (input_in D t p q data l r)
    (value_pos hD ht) h1 h2 hs
  exact small_scaled hD ht h hk hw

end Kasumi.Impact.Envelope.Blocking
#print axioms Kasumi.Impact.Envelope.Blocking.small_rejects
#print axioms Kasumi.Impact.Envelope.Blocking.small_scaled
#print axioms Kasumi.Impact.Envelope.Blocking.sparse_three
#print axioms Kasumi.Impact.Envelope.Blocking.sparse_two
