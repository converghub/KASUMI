import ImpactBlockingWorking

/-! A strict final bound by unordered four-element subsets when the initial
four sites are distinct. Repeated slots are also permitted, with a weaker
polynomial bound. Each exchange involves just five sites. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.FourSite
open Quadratic Set

variable {ι : Type*} {A : ι → Reading} {t τ σ p q u v : ℝ} {r s : Quote}

variable {K : Subfield ℝ} {b c : Packet ι} {i : ι}

variable {run : ℕ → Packet ι}

def Finished (t τ σ p q : ℝ) (A : ι → Reading) (run : ℕ → Packet ι) (n : ℕ) :=
  let b := run n
  Stationary (width t τ σ p q A) b.u b.r (reindex (embed b.f) b.w) ∧
  ((∃ v, Strict (sensor t τ σ p q A) v) ↔ 0 < b.u) ∧
  (b.u ≤ 0 → Refutes (width t τ σ p q A) (reindex (embed b.f) b.w)) ∧
  ∀ m, n ≤ m → run m = b

theorem same (ht : 0 < t) (h : Certified t τ σ p q A b)
    (hc : Certified t τ σ p q A c) (he : range b.f = range c.f) : b.u = c.u :=
  le_antisymm (subset_value ht hc h he.ge) (subset_value ht h hc he.le)

variable [Finite ι]

theorem finish (ht : 0 < t) (h0 : Certified t τ σ p q A (run 0))
    (h : ∀ n, Move t τ σ p q A (run n) (run (n+1))) {n : ℕ}
    (hs : Solved t τ σ p q A (run n)) : Finished t τ σ p q A run n := by
  letI : Nonempty ι := ⟨(run n).f 0⟩
  have he := lift (invariant h0 h n) hs
  refine ⟨he,decision ht he,negative_peak ht he,?_⟩
  intro m hm
  induction m,hm using Nat.le_induction with
  | base => rfl
  | succ m _ ih =>
    rcases h m with ⟨_,hh⟩|⟨i,hi⟩
    · exact hh.trans ih
    rw [ih] at hi
    exact (hi.1 (subfeasible (join (run n) i) hs)).elim

theorem budget {β : Type*} [Fintype β] (ht : 0 < t)
    (h0 : Certified t τ σ p q A (run 0)) (h : ∀ n, Move t τ σ p q A (run n) (run (n+1)))
    (code : ℕ → β) (hc : ∀ i j, code i = code j → range (run i).f = range (run j).f) :
    ∃ n < Fintype.card β, Finished t τ σ p q A run n := by
  by_contra! hn
  have hs := strict ht h0 h (fun n hn' => mt (finish ht h0 h) (hn n hn'))
  have hi : Function.Injective (fun i : Fin (Fintype.card β+1) => code i.val) := by
    intro i j he
    exact hs.injective (same ht (invariant h0 h i.val) (invariant h0 h j.val) (hc _ _ he))
  have hh := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_fin] at hh
  omega

omit [Finite ι] in
theorem key_range [DecidableEq ι] (f g : Fin 4 → ι)
    (h : Finset.univ.image f = Finset.univ.image g) : range f = range g := by
  ext i
  have he := congrArg (fun s : Finset ι => i ∈ s) h
  simpa using he

variable [Fintype ι]

omit [Finite ι] in
theorem quartic (ht : 0 < t) (h0 : Certified t τ σ p q A (run 0))
    (h : ∀ n, Move t τ σ p q A (run n) (run (n+1))) :
    ∃ n < (Fintype.card ι)^4, Finished t τ σ p q A run n := by
  classical
  have hh := budget ht h0 h (fun n => (run n).f) (fun _ _ he => congrArg range he)
  simpa [Fintype.card_fun] using hh

omit [Finite ι] in
theorem binomial (ht : 0 < t) (h0 : Certified t τ σ p q A (run 0))
    (h : ∀ n, Move t τ σ p q A (run n) (run (n+1))) (hf : Function.Injective (run 0).f) :
    ∃ n < (Fintype.card ι).choose 4, Finished t τ σ p q A run n := by
  classical
  let code (n : ℕ) : (Finset.univ : Finset ι).powersetCard 4 :=
    ⟨Finset.univ.image (run n).f,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [Finset.card_image_of_injective _ (injective ht h0 h hf n)]; simp⟩⟩
  have hh := budget ht h0 h code (fun i j he => key_range _ _ (congrArg Subtype.val he))
  simpa [Finset.card_powersetCard] using hh

end Kasumi.Impact.Envelope.Blocking.FourSite
#print axioms Kasumi.Impact.Envelope.Blocking.FourSite.same
#print axioms Kasumi.Impact.Envelope.Blocking.FourSite.finish
#print axioms Kasumi.Impact.Envelope.Blocking.FourSite.budget
#print axioms Kasumi.Impact.Envelope.Blocking.FourSite.key_range
#print axioms Kasumi.Impact.Envelope.Blocking.FourSite.quartic
#print axioms Kasumi.Impact.Envelope.Blocking.FourSite.binomial
