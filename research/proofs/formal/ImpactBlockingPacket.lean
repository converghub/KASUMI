import ImpactBlockingBudget
import ImpactBlockingPivot

/-! A four-site working set includes both floors internally. Prices, signed
width and a small certificate travel with the set. A single additional site
is enough to witness any failure of the global test. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.FourSite
open Quadratic Set

structure Packet (ι : Type*) where
  f : Fin 4 → ι
  u : ℝ
  r : Quote
  w : Weights (Cut (Fin 4))

variable {ι : Type*} {A : ι → Reading} {t τ σ p q u v : ℝ} {r s : Quote}

variable {K : Subfield ℝ} {b c : Packet ι} {i : ι}

def Certified (t τ σ p q : ℝ) (A : ι → Reading) (b : Packet ι) :=
  Stationary (width t τ σ p q (A ∘ b.f)) b.u b.r b.w

def InField (K : Subfield ℝ) (b : Packet ι) :=
  b.u ∈ K ∧ quoteOver K b.r ∧ weightOver K b.w

def join (b : Packet ι) (i : ι) : Fin 5 → ι := Fin.cons i b.f

def Breaks (t τ σ p q : ℝ) (A : ι → Reading) (b : Packet ι) (i : ι) :=
  ¬ Feasible (width t τ σ p q (A ∘ join b i)) b.u b.r

def Solved (t τ σ p q : ℝ) (A : ι → Reading) (b : Packet ι) :=
  Feasible (width t τ σ p q A) b.u b.r

theorem start (hk : Input K t τ σ p q A) (ht : 0 < t) (f : Fin 4 → ι) :
    ∃ b, b.f = f ∧ Certified t τ σ p q A b ∧ InField K b := by
  obtain ⟨u,r,w,h,hu,hr,hw⟩ := peak_over (subinput f hk) ht
  exact ⟨⟨f,u,r,w⟩,rfl,h,hu,hr,hw⟩

theorem old (b : Packet ι) (i : ι) : join b i ∘ Fin.succ = b.f := by
  funext j
  simp [join]

theorem lift (h : Certified t τ σ p q A b) (hf : Solved t τ σ p q A b) :
    Stationary (width t τ σ p q A) b.u b.r (reindex (embed b.f) b.w) := by
  unfold Certified at h
  rw [subrows] at h
  exact ⟨hf,h.ha,h.hb,h.hc,h.ei,h.ej,h.ek,h.hx,h.hy⟩

theorem dominates {κ : Type*} [Finite κ] [Nonempty κ] {D : κ → Reading}
    {w : Weights (Cut κ)} (ht : 0 < t)
    (h : Stationary (width t τ σ p q D) u r w)
    (hv : Feasible (width t τ σ p q D) v s) : v ≤ u :=
  sub_nonneg.mp ((mul_nonneg ht.le (Quadratic.norm_nonneg _)).trans (drop ht h hv))

theorem tight (ht : 0 < t) (h : Certified t τ σ p q A b) {a c : Fin 4}
    (hm : Minima t τ σ (A ∘ b.f) b.r a c) :
    low t τ σ (A ∘ b.f) b.r a + high t τ σ (A ∘ b.f) b.r c = b.u := by
  obtain ⟨h1,h2,h3⟩ := (closed_width hm).mp (Stationary.feasible h)
  exact le_antisymm (dominates ht h ((closed_width hm).mpr ⟨h1,h2,le_rfl⟩)) h3

theorem breaks_iff (ht : 0 < t) (h : Certified t τ σ p q A b) {a c : Fin 4}
    (hm : Minima t τ σ (A ∘ b.f) b.r a c) :
    Breaks t τ σ p q A b i ↔
      low t τ σ A b.r i < low t τ σ A b.r (b.f a) ∨
      high t τ σ A b.r i < high t τ σ A b.r (b.f c) := by
  have he : low t τ σ A b.r (b.f a) + high t τ σ A b.r (b.f c) = b.u := tight ht h hm
  constructor
  · intro hb
    by_contra! hf
    apply hb
    have hm' : Minima t τ σ (A ∘ join b i) b.r a.succ c.succ := by
      constructor
      · intro j
        cases j using Fin.cases with
        | zero => exact hf.1
        | succ k => exact hm.left k
      intro j
      cases j using Fin.cases with
      | zero => exact hf.2
      | succ k => exact hm.right k
    obtain ⟨hx,hy,hz⟩ := (closed_width hm).mp (Stationary.feasible h)
    exact (closed_width hm').mpr ⟨hx,hy,hz⟩
  rintro (hl|hh) hf
  · have hz := hf (.inl (0,c.succ))
    rw [pair_eval,sub_nonneg] at hz
    change b.u ≤ low t τ σ A b.r i + high t τ σ A b.r (b.f c) at hz
    linarith
  have hz := hf (.inl (a.succ,0))
  rw [pair_eval,sub_nonneg] at hz
  change b.u ≤ low t τ σ A b.r (b.f a) + high t τ σ A b.r i at hz
  linarith

end Kasumi.Impact.Envelope.Blocking.FourSite
#print axioms Kasumi.Impact.Envelope.Blocking.FourSite.start
#print axioms Kasumi.Impact.Envelope.Blocking.FourSite.old
#print axioms Kasumi.Impact.Envelope.Blocking.FourSite.lift
#print axioms Kasumi.Impact.Envelope.Blocking.FourSite.dominates
#print axioms Kasumi.Impact.Envelope.Blocking.FourSite.tight
#print axioms Kasumi.Impact.Envelope.Blocking.FourSite.breaks_iff
