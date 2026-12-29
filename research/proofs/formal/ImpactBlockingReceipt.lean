import ImpactBlockingTail
import ImpactBlockingSparse
import ImpactBlockingReport

/-! The stopping event has a purely integer description. It is exactly
when the current tuple supports a width certificate passing the global
two-minimum scan and stationarity checks. The estimation guarantee follows
from the same receipt whenever the hidden state is admissible. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Sample
open Quadratic Set
open Classical

open Receipt

variable {D t p q : ℤ} {data : List Receipt.Row} {l r : Fin data.length} {m : ℕ}

def experiment (hD : 0 < D) (ht : 0 < t) (p q : ℤ) (data : List Receipt.Row)
    (l r : Fin data.length) : Data (Fin data.length) :=
  ⟨Receipt.value D t,(table D data r).τ,(table D data l).s,Receipt.value D p,
    Receipt.value D q,table D data,value_pos hD ht⟩

def Supports (D t p q : ℤ) (data : List Receipt.Row) (l r : Fin data.length)
    (f : Fin m → Fin data.length) :=
  ∃ c z, check D t p q data l r c = true ∧ c.support = expand f z

theorem descends {ι : Type*} {d : Data ι} {f : Fin m → ι} {u : ℝ} {s : Quote}
    {w : Weights (Cut (Fin m))}
    (h : Stationary (width d.t d.τ d.σ d.p d.q d.A) u s (reindex (embed f) w)) :
    Stationary (rows d f) u s w := by
  have he : Feasible (rows d f) u s := subfeasible f h.feasible
  rw [rows,subrows] at he ⊢
  exact ⟨he,h.ha,h.hb,h.hc,h.ei,h.ej,h.ek,h.hx,h.hy⟩

theorem stopping [NeZero m] (hD : 0 < D) (ht : 0 < t)
    (p q : ℤ) (data : List Receipt.Row) (l r : Fin data.length) (f : Fin m → Fin data.length) :
    (∀ i, ¬ changes (experiment hD ht p q data l r) f i) ↔ Supports D t p q data l r f := by
  letI : Nonempty (Fin data.length) := ⟨l⟩
  let d := experiment hD ht p q data l r
  constructor
  · intro hn
    obtain ⟨u,s,w,h,hu,hs,hw⟩ := peak_over (subinput f (input_in D t p q data l r)) d.pos
    obtain ⟨v,hv,rfl,rfl⟩ := point_exists hu hs
    obtain ⟨z,hz⟩ := support_exists h hw
    obtain ⟨a,b,hm⟩ := minima d.t d.τ d.σ d.A (prices v)
    have he := certificate (d := d) (f := f) hz hn
    exact ⟨⟨v,a,b,expand f z⟩,z,check_iff.mpr ⟨⟨hD,ht,hv⟩,hm,he⟩,rfl⟩
  rintro ⟨c,z,hc,he⟩
  apply done.mpr
  have hs := sound hc
  rw [multipliers,he] at hs
  have h : Stationary (width d.t d.τ d.σ d.p d.q d.A) (scoreOf c) (quoteOf c)
      (reindex (embed f) (factors z)) := hs
  exact (value (descends (d := d) h)).trans (value (d := d) (f := id) h).symm

theorem integer_run [NeZero m] (hD : 0 < D) (ht : 0 < t)
    {weights : ℕ → Fin data.length → ℕ} {draws : ℕ → Fin m → Fin data.length}
    (h : Run (experiment hD ht p q data l r) weights draws) :
    ∃ j < 13 * (data.length.log2 + 1), Supports D t p q data l r (draws j) := by
  letI : Nonempty (Fin data.length) := ⟨l⟩
  obtain ⟨j,hj,hs⟩ := logarithmic h
  rw [Fintype.card_fin] at hj
  exact ⟨j,hj,(stopping hD ht p q data l r _).mp hs⟩

end Kasumi.Impact.Envelope.Blocking.Sample
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.descends
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.stopping
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.integer_run
