import ImpactBlockingReplace

/-! A terminating working-set method, with no perturbation or prescribed
tie-breaking. Every iterate can be kept in the field of the input data. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.FourSite
open Quadratic Set

variable {ι : Type*} {A : ι → Reading} {t τ σ p q u v : ℝ} {r s : Quote}

variable {K : Subfield ℝ} {b c : Packet ι} {i : ι}

def Move (t τ σ p q : ℝ) (A : ι → Reading) (b c : Packet ι) :=
  (Solved t τ σ p q A b ∧ c = b) ∨ ∃ i, Replace t τ σ p q A b i c

theorem subset_value (ht : 0 < t) (h : Certified t τ σ p q A b)
    (hc : Certified t τ σ p q A c) (hf : range b.f ⊆ range c.f) : c.u ≤ b.u := by
  choose g hg using fun i => hf (mem_range_self (f := b.f) i)
  have he : c.f ∘ g = b.f := funext hg
  have hs := subfeasible g (Stationary.feasible hc)
  rw [Function.comp_assoc,he] at hs
  exact dominates ht h hs

theorem must_enter (ht : 0 < t) (h : Certified t τ σ p q A b)
    (he : Replace t τ σ p q A b i c) : i ∈ range c.f := by
  by_contra hn
  apply (not_le.mpr (progress ht h he))
  apply subset_value ht he.2.1 h
  obtain ⟨j,hj⟩ := he.2.2.2
  rw [hj] at hn ⊢
  rintro _ ⟨k,rfl⟩
  have hz : j.succAbove k ≠ 0 := by
    intro hz
    exact hn ⟨k,by rw [Function.comp_apply,hz]; rfl⟩
  obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq hz
  exact ⟨l,by rw [Function.comp_apply,← hl]; rfl⟩

theorem move_in (hk : Input K t τ σ p q A) (ht : 0 < t)
    (h : Certified t τ σ p q A b) (hb : InField K b) :
    ∃ c, Move t τ σ p q A b c ∧ Certified t τ σ p q A c ∧ InField K c := by
  by_cases hs : Solved t τ σ p q A b
  · exact ⟨b,Or.inl ⟨hs,rfl⟩,h,hb⟩
  obtain ⟨i,hi⟩ := not_forall.mp (mt (scan ht h).mpr hs)
  obtain ⟨c,hc,hc'⟩ := replace_in hk ht (not_not.mp hi)
  exact ⟨c,Or.inr ⟨i,hc⟩,hc.2.1,hc'⟩

theorem run_in (hk : Input K t τ σ p q A) (ht : 0 < t) (f : Fin 4 → ι) :
    ∃ run : ℕ → Packet ι, (run 0).f = f ∧ Certified t τ σ p q A (run 0) ∧
      ∀ n, InField K (run n) ∧ Move t τ σ p q A (run n) (run (n+1)) := by
  let State := {b : Packet ι // Certified t τ σ p q A b ∧ InField K b}
  have he (x : State) : ∃ y : State, Move t τ σ p q A x.val y.val := by
    obtain ⟨c,hc,hh⟩ := move_in hk ht x.property.1 x.property.2
    exact ⟨⟨c,hh⟩,hc⟩
  choose step hs using he
  obtain ⟨b,hf,hb⟩ := start hk ht f
  let run (n : ℕ) := Nat.rec (motive := fun _ => State) ⟨b,hb⟩ (fun _ x => step x) n
  exact ⟨fun n => (run n).val,hf,hb.1,fun n => ⟨(run n).property.2,hs _⟩⟩

variable {run : ℕ → Packet ι}

theorem invariant (h0 : Certified t τ σ p q A (run 0))
    (h : ∀ n, Move t τ σ p q A (run n) (run (n+1))) (n : ℕ) :
    Certified t τ σ p q A (run n) := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    rcases h n with ⟨_,he⟩|⟨_,he⟩
    · exact he.symm ▸ ih
    exact he.2.1

theorem injective (ht : 0 < t) (h0 : Certified t τ σ p q A (run 0))
    (h : ∀ n, Move t τ σ p q A (run n) (run (n+1))) (hf : Function.Injective (run 0).f)
    (n : ℕ) : Function.Injective (run n).f := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rcases h n with ⟨_,he⟩|⟨_,he⟩
    · exact he.symm ▸ ih
    exact distinct ht (invariant h0 h n) he ih

theorem strict (ht : 0 < t) (h0 : Certified t τ σ p q A (run 0))
    (h : ∀ n, Move t τ σ p q A (run n) (run (n+1))) {N : ℕ}
    (hn : ∀ n < N, ¬ Solved t τ σ p q A (run n)) :
    StrictAnti fun n : Fin (N+1) => (run n.val).u := by
  apply Fin.strictAnti_iff_succ_lt.mpr
  intro n
  rcases h n.val with ⟨hs,_⟩|⟨_,he⟩
  · exact (hn _ n.isLt hs).elim
  exact progress ht (invariant h0 h _) he

end Kasumi.Impact.Envelope.Blocking.FourSite
#print axioms Kasumi.Impact.Envelope.Blocking.FourSite.subset_value
#print axioms Kasumi.Impact.Envelope.Blocking.FourSite.must_enter
#print axioms Kasumi.Impact.Envelope.Blocking.FourSite.move_in
#print axioms Kasumi.Impact.Envelope.Blocking.FourSite.run_in
#print axioms Kasumi.Impact.Envelope.Blocking.FourSite.invariant
#print axioms Kasumi.Impact.Envelope.Blocking.FourSite.injective
#print axioms Kasumi.Impact.Envelope.Blocking.FourSite.strict
