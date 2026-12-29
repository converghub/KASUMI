import ImpactBlockingSample

/-! One comparison to each of the two sample minima tests a new site.
Every unsuccessful sample violates a site of any fixed full-data basis. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Sample
open Quadratic Set
open Classical

variable {ι : Type*} {d : Data ι} {m : ℕ}

variable [NeZero m] {f : Fin m → ι} {i : ι} {u : ℝ} {r : Quote}
  {w : Weights (Cut (Fin m))} {a b : Fin m}

theorem tight (h : Stationary (rows d f) u r w)
    (hm : Minima d.t d.τ d.σ (d.A ∘ f) r a b) :
    low d.t d.τ d.σ d.A r (f a) + high d.t d.τ d.σ d.A r (f b) = u := by
  obtain ⟨h1,h2,h3⟩ := (closed_width hm).mp h.feasible
  exact le_antisymm (FourSite.dominates d.pos h ((closed_width hm).mpr ⟨h1,h2,le_rfl⟩)) h3

theorem changes_iff (h : Stationary (rows d f) u r w)
    (hm : Minima d.t d.τ d.σ (d.A ∘ f) r a b) :
    changes d f i ↔ low d.t d.τ d.σ d.A r i < low d.t d.τ d.σ d.A r (f a) ∨
      high d.t d.τ d.σ d.A r i < high d.t d.τ d.σ d.A r (f b) := by
  have he := tight h hm
  have hf : range f ⊆ range (Fin.cons i f : Fin (m+1) → ι) := by
    rintro _ ⟨k,rfl⟩
    exact ⟨k.succ,rfl⟩
  rw [changes,strict_iff h hf]
  constructor
  · intro hb
    by_contra! hg
    apply hb
    have hm' : Minima d.t d.τ d.σ (d.A ∘ (Fin.cons i f : Fin (m+1) → ι)) r a.succ b.succ := by
      constructor
      · intro j
        cases j using Fin.cases with
        | zero => exact hg.1
        | succ k => exact hm.left k
      intro j
      cases j using Fin.cases with
      | zero => exact hg.2
      | succ k => exact hm.right k
    exact (closed_width hm').mpr ((closed_width hm).mp h.feasible)
  rintro (hl|hh) hg
  · have hz := hg (.inl (0,b.succ))
    rw [rows,pair_eval,sub_nonneg] at hz
    change u ≤ low d.t d.τ d.σ d.A r i + high d.t d.τ d.σ d.A r (f b) at hz
    linarith
  have hz := hg (.inl (a.succ,0))
  rw [rows,pair_eval,sub_nonneg] at hz
  change u ≤ low d.t d.τ d.σ d.A r (f a) + high d.t d.τ d.σ d.A r i at hz
  linarith

theorem test {κ : Type*} {g : κ → ι} (h : Stationary (rows d f) u r w)
    (hn : ∀ j, ¬ changes d f (g j)) : Feasible (rows d g) u r := by
  obtain ⟨a,b,hm⟩ := minima d.t d.τ d.σ (d.A ∘ f) r
  have hf (j : κ) := not_or.mp (mt (changes_iff h hm).mpr (hn j))
  have he := tight h hm
  rintro (⟨j,k⟩|z)
  · rw [rows,pair_eval,sub_nonneg,← he]
    exact add_le_add (not_lt.mp (hf j).1) (not_lt.mp (hf k).2)
  exact h.feasible (.inr z)

theorem certificate (h : Stationary (rows d f) u r w)
    (hn : ∀ i, ¬ changes d f i) :
    Stationary (width d.t d.τ d.σ d.p d.q d.A) u r (reindex (embed f) w) := by
  have he := test (g := id) h hn
  rw [rows,subrows] at h
  exact ⟨he,h.ha,h.hb,h.hc,h.ei,h.ej,h.ek,h.hx,h.hy⟩

variable [Finite ι] [Nonempty ι]

theorem done : (∀ i, ¬ changes d f i) ↔ score d f = score d id := by
  constructor
  · intro hn
    obtain ⟨r,w,h⟩ := optimum d f
    exact (value (d := d) (f := id) (certificate h hn)).symm
  intro he i hi
  apply not_le.mpr hi
  rw [he]
  exact mono d (fun x _ => ⟨x,rfl⟩)

theorem hits {g : Fin 4 → ι} (hg : score d g = score d id)
    (h : ¬ ∀ i, ¬ changes d f i) : ∃ j, changes d f (g j) := by
  by_contra! hn
  obtain ⟨r,w,hs⟩ := optimum d f
  obtain ⟨_,_,ht⟩ := optimum d g
  have he := FourSite.dominates d.pos ht (test hs hn)
  rw [hg] at he
  exact h (done.mpr (le_antisymm he (mono d (fun x _ => ⟨x,rfl⟩))))

end Kasumi.Impact.Envelope.Blocking.Sample
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.tight
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.changes_iff
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.test
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.certificate
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.done
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.hits
