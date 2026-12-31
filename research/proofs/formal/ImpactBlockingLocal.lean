import ImpactBlockingSparse

/-! A packet using a short list of sites rules out a smooth reading even on that list
alone. The target point is the one in the original experiment, held fixed. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking
open Quadratic Set

open Receipt

variable {n : ℕ} {D t p q : ℤ} {data : List Receipt.Row} {l r : Fin data.length}

variable {m : ℕ} {f : Fin m → Fin data.length} {z : Surd.Obstruction m}

theorem rejects_selected [NeZero m] (hu : CappedCheck.hidden data l r = true)
    (h : Surd.contradictionTest D t p q data l r (expand f z) = true) :
    ¬ ∃ F, screened (value D t) (target (table D data) l r) (value D p) (value D q) F ∧
        Reads (table D data ∘ f) F := by
  simp only [Surd.contradictionTest,decide_eq_true_eq] at h
  obtain ⟨hD,ht,ha,hb,hc,hd,hk,he⟩ := h
  have hD' : 0 < (D:ℝ) := Int.cast_pos.mpr hD
  rintro ⟨F,hF,hr⟩
  have hx := hidden_sub (τ := (table D data r).τ) (σ := (table D data l).s)
    f (CappedCheck.away hD hu)
  obtain ⟨s,hs⟩ := reduce.mp ⟨_,sensor_enter (value_pos hD ht) hx hF hr⟩
  rw [subrows] at hs
  have hpos (i : Surd.Cut m) : 0 < Surd.polynomial
      (Surd.clause (Surd.encode D t p q data l r) (embed f i)) 0 s := by
    rw [(clause_model hD t p q data l r _).2.2]
    exact mul_pos (by positivity) (hs i)
  exact Surd.excluded hd hk he (Surd.plus_pos
    (Surd.plus_pos (Surd.times_pos ha (hpos z.i)) (Surd.times_pos hb (hpos z.j)))
    (Surd.times_pos hc (hpos z.k)))

theorem lower_bound [NeZero m] (hu : CappedCheck.hidden data l r = true)
    (h : ∀ f : Fin m → Fin data.length, ∃ F,
      screened (value D t) (target (table D data) l r) (value D p) (value D q) F ∧
        Reads (table D data ∘ f) F) :
    ¬ Small m D t p q data l r := by
  rintro ⟨f,_,he⟩
  exact rejects_selected hu he (h f)

end Kasumi.Impact.Envelope.Blocking
#print axioms Kasumi.Impact.Envelope.Blocking.rejects_selected
#print axioms Kasumi.Impact.Envelope.Blocking.lower_bound
