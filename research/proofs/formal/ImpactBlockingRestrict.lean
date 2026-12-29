import ImpactBlockingHelly
import ImpactBlockingField

/-! Subtables and pullback of the lifted constraints. A subsystem blocking the
peak preserves the peak value and both of its optimizing prices exactly. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking
open Quadratic Set

variable {ι : Type*} {A : ι → Reading} {t τ σ p q u v : ℝ} {r s : Quote}

variable {κ : Type*} {f : κ → ι} {I : Finset ι} {B : Finset Bool} {K : Subfield ℝ}

def embed (f : κ → ι) : Cut κ → Cut ι :=
  Sum.elim (fun ij => .inl (f ij.1,f ij.2)) Sum.inr

theorem subrows : width t τ σ p q (A ∘ f) = width t τ σ p q A ∘ embed f := by
  funext i
  rcases i with ⟨i,j⟩|b <;> rfl

theorem subfeasible (f : κ → ι) (h : Feasible (width t τ σ p q A) u r) :
    Feasible (width t τ σ p q (A ∘ f)) u r := by
  rw [subrows]
  exact fun i => h (embed f i)

theorem substrict (f : κ → ι) (h : Strict (width t τ σ p q A) u) :
    Strict (width t τ σ p q (A ∘ f)) u := by
  rw [subrows]
  obtain ⟨r,hr⟩ := h
  exact ⟨r,fun i => hr (embed f i)⟩

theorem subinput (f : κ → ι) (hk : Input K t τ σ p q A) :
    Input K t τ σ p q (A ∘ f) :=
  ⟨hk.time,hk.volume,hk.entropy,hk.pressure,hk.temperature,fun i => hk.readings (f i)⟩

theorem subreads (f : κ → ι) {F : Plane → ℝ} (hr : Reads A F) : Reads (A ∘ f) F :=
  fun i => hr (f i)

theorem extend {w : Weights (Cut κ)} (f : κ → ι)
    (h : Refutes (width t τ σ p q (A ∘ f)) w) :
    Refutes (width t τ σ p q A) (reindex (embed f) w) := by
  rw [subrows] at h
  exact ⟨h.ha,h.hb,h.hc,h.negative⟩

variable [Finite κ] [Nonempty κ]

theorem retains (hf : ∀ i ∈ I, ∃ j, f j = i) (h : ¬ Meets t τ σ p q u A I B) :
    ¬ Strict (width t τ σ p q (A ∘ f)) u := by
  intro he
  obtain ⟨x,hx⟩ := lifted.mpr he
  refine h ⟨x,?_,fun b _ => hx (.inr b)⟩
  intro i hi
  obtain ⟨j,rfl⟩ := hf i hi
  exact hx (.inl j)

theorem saved (ht : 0 ≤ t) (hf : ∀ i ∈ I, ∃ j, f j = i)
    (h : ¬ Meets t τ σ p q u A I B) (hr : Feasible (width t τ σ p q A) u r) :
    ∃ w, Stationary (width t τ σ p q (A ∘ f)) u r w :=
  (exact_test (by positivity : 0 ≤ 2*t) (curvature t τ σ p q (A ∘ f))).mp
    ⟨subfeasible f hr,retains hf h⟩

theorem saved_over (hk : Input K t τ σ p q A) (hf : ∀ i ∈ I, ∃ j, f j = i)
    (h : ¬ Meets t τ σ p q u A I B) (he : Feasible (width t τ σ p q A) u r)
    (hr : quoteOver K r) :
    ∃ w, Stationary (width t τ σ p q (A ∘ f)) u r w ∧ weightOver K w :=
  extract_over (width_in (subinput f hk)) hr ⟨subfeasible f he,retains hf h⟩

end Kasumi.Impact.Envelope.Blocking
#print axioms Kasumi.Impact.Envelope.Blocking.subrows
#print axioms Kasumi.Impact.Envelope.Blocking.subfeasible
#print axioms Kasumi.Impact.Envelope.Blocking.substrict
#print axioms Kasumi.Impact.Envelope.Blocking.subinput
#print axioms Kasumi.Impact.Envelope.Blocking.subreads
#print axioms Kasumi.Impact.Envelope.Blocking.extend
#print axioms Kasumi.Impact.Envelope.Blocking.retains
#print axioms Kasumi.Impact.Envelope.Blocking.saved
#print axioms Kasumi.Impact.Envelope.Blocking.saved_over
