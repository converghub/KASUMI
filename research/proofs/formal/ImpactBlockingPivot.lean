import ImpactBlockingExchange

/-! An input-field run with a most violated row exists. Every admissible exchange
run terminates. The decision uses the sign of the final width, including equality. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking
open Quadratic Set

variable {ι : Type*} {A : ι → Reading} {t τ σ p q u v : ℝ} {r s : Quote}

variable {K : Subfield ℝ} {Z : Cut ι → Row} {b c : Basis (Cut ι)}
  {run : ℕ → Basis (Cut ι)} {a : ι × ι}

def Greedy (Z : Cut ι → Row) (b c : Basis (Cut ι)) :=
  (Feasible Z b.u b.r ∧ c = b) ∨
  ∃ i, Least Z b.u b.r i ∧ Exchange Z (-1) b i c

theorem greedy_step (h : Greedy Z b c) : Step Z (-1) b c := by
  rcases h with h|⟨i,_,he⟩
  · exact Or.inl h
  exact Or.inr ⟨i,he⟩

theorem improving (ht : 0 < t) (h : Optimal (width t τ σ p q A) (-1) b)
    {i : Cut ι} (he : Exchange (width t τ σ p q A) (-1) b i c) :
    c.u < b.u ∧ ∃ j, indices c j = i := by
  have ht' : 0 < 2*t := by positivity
  exact ⟨by simpa using progress ht' (curvature t τ σ p q A) h he,
    must_enter ht' (curvature t τ σ p q A) h he⟩

theorem next_in [Finite ι] [Nonempty ι] (hk : Input K t τ σ p q A) (ht : 0 < t)
    (h : Optimal (width t τ σ p q A) (-1) b) (hb : Over K b) :
    ∃ c, Greedy (width t τ σ p q A) b c ∧ Over K c := by
  obtain ⟨v,_,hs⟩ := baseline t τ σ p q A
  obtain ⟨i,j,hm⟩ := minima t τ σ A b.r
  obtain ⟨z,_,hz⟩ := three_tests hm b.u p q
  rcases le_or_gt 0 (eval (width t τ σ p q A z) b.u b.r) with he|he
  · exact ⟨b,Or.inl ⟨fun k => he.trans (hz k),rfl⟩,hb⟩
  obtain ⟨c,hc,hk'⟩ := pivot_in hk ht hs h he
  exact ⟨c,Or.inr ⟨z,hz,hc⟩,hk'⟩

theorem iterate_in [Finite ι] (hk : Input K t τ σ p q A) (ht : 0 < t) (a : ι × ι) :
    let Z := width t τ σ p q A
    ∃ run : ℕ → Basis (Cut ι), run 0 = seed Z (.inl a) ∧
      ∀ n, Over K (run n) ∧ Greedy Z (run n) (run (n+1)) := by
  letI : Nonempty ι := ⟨a.1⟩
  let Z := width t τ σ p q A
  let State := {b : Basis (Cut ι) // Optimal Z (-1) b ∧ Over K b}
  have he (b : State) : ∃ c : State, Greedy Z b.val c.val := by
    obtain ⟨c,hc,ho⟩ := next_in hk ht b.property.1 b.property.2
    exact ⟨⟨c,propagate b.property.1 (greedy_step hc),ho⟩,hc⟩
  choose F hF using he
  let init : State := ⟨_,initial (by positivity : 0 < 2*t) (curvature t τ σ p q A)
    (seed_dir t τ σ p q A a),seed_in hk ht a⟩
  let run (n : ℕ) := Nat.rec (motive := fun _ => State) init (fun _ y => F y) n
  exact ⟨fun n => (run n).val,rfl,fun n => ⟨(run n).property.2,hF (run n)⟩⟩

theorem terminates [Fintype ι] (ht : 0 < t)
    (h0 : run 0 = seed (width t τ σ p q A) (.inl a))
    (h : ∀ n, Step (width t τ σ p q A) (-1) (run n) (run (n+1))) :
    ∃ n < (Fintype.card ι ^ 2 + 2)^3,
      Stationary (width t τ σ p q A) (run n).u (run n).r (run n).w ∧
      ((∃ v, Strict (sensor t τ σ p q A) v) ↔ 0 < (run n).u) ∧
      ((run n).u ≤ 0 → Refutes (width t τ σ p q A) (run n).w) ∧
      (∀ v s, Feasible (width t τ σ p q A) v s →
        t*normSq (s-(run n).r) ≤ (run n).u-v) ∧
      ∀ m, n ≤ m → run m = run n := by
  letI : Nonempty ι := ⟨a.1⟩
  have ho := initial (by positivity : 0 < 2*t) (curvature t τ σ p q A)
    (seed_dir t τ σ p q A a)
  obtain ⟨n,hn,hc,_,hf⟩ := finite_termination (by positivity : 0 < 2*t)
    (curvature t τ σ p q A) run (h0.symm ▸ ho) h
  refine ⟨n,?_,hc,decision ht hc,negative_peak ht hc,fun v s => drop ht hc,hf⟩
  simpa [Cut,sq] using hn

end Kasumi.Impact.Envelope.Blocking
#print axioms Kasumi.Impact.Envelope.Blocking.greedy_step
#print axioms Kasumi.Impact.Envelope.Blocking.improving
#print axioms Kasumi.Impact.Envelope.Blocking.next_in
#print axioms Kasumi.Impact.Envelope.Blocking.iterate_in
#print axioms Kasumi.Impact.Envelope.Blocking.terminates
