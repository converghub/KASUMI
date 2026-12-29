import ImpactQuadraticRank

/-! Every choice of violated row terminates, provided the original strict inequalities are consistent. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Quadratic
open Filter Set
open scoped Topology RealInnerProductSpace

variable {ι : Type*} {Z : ι → Row} {w : Weights ι} {u v t : ℝ} {r s : Quote}

variable {μ : ℝ} {b c : Basis ι} {i : ι}


theorem finished (h : Optimal Z μ b) (he : Feasible Z b.u b.r) :
    Stationary Z b.u b.r b.w := by
  exact ⟨he,h.1.ha,h.1.hb,h.1.hc,h.1.ei,h.1.ej,h.1.ek,h.1.hx,h.1.hy⟩

def Step (Z : ι → Row) (μ : ℝ) (b c : Basis ι) :=
  (Feasible Z b.u b.r ∧ c = b) ∨ ∃ i, Exchange Z μ b i c

theorem step_exists (ht : 0 < t) (hz : Curvature t Z) (hv : Strict Z v)
    (h : Optimal Z μ b) : ∃ c, Step Z μ b c := by
  by_cases hf : Feasible Z b.u b.r
  · exact ⟨b,Or.inl ⟨hf,rfl⟩⟩
  unfold Feasible at hf
  push_neg at hf
  obtain ⟨i,hi⟩ := hf
  obtain ⟨c,hc⟩ := pivot_exists ht hz hv h hi
  exact ⟨c,Or.inr ⟨i,hc⟩⟩

theorem propagate (h : Optimal Z μ b) (hc : Step Z μ b c) : Optimal Z μ c := by
  rcases hc with ⟨_,rfl⟩|⟨_,he⟩
  · exact h
  exact he.optimal

theorem iterate (ht : 0 < t) (hz : Curvature t Z) (hv : Strict Z v)
    (h : Optimal Z μ b) : ∃ run : ℕ → Basis ι, run 0 = b ∧ ∀ n, Step Z μ (run n) (run (n+1)) := by
  have hh (x : {d : Basis ι // Optimal Z μ d}) :
      ∃ y : {d : Basis ι // Optimal Z μ d}, Step Z μ x.val y.val := by
    obtain ⟨y,hy⟩ := step_exists ht hz hv x.property
    exact ⟨⟨y,propagate x.property hy⟩,hy⟩
  choose F hF using hh
  let run (n : ℕ) : {d : Basis ι // Optimal Z μ d} := Nat.rec (motive := fun _ => {d : Basis ι // Optimal Z μ d}) ⟨b,h⟩ (fun _ x => F x) n
  exact ⟨fun n => (run n).val,rfl,fun n => hF (run n)⟩

variable [Fintype ι]

theorem finite_termination (ht : 0 < t) (hz : Curvature t Z)
    (run : ℕ → Basis ι) (h : Optimal Z μ (run 0))
    (step : ∀ n, Step Z μ (run n) (run (n+1))) :
    ∃ n < (Fintype.card ι)^3,
      Stationary Z (run n).u (run n).r (run n).w ∧ 0 < μ*mass Z (run n).w ∧
      ∀ m, n ≤ m → run m = run n := by
  have ho (n : ℕ) : Optimal Z μ (run n) := by
    induction n with
    | zero => exact h
    | succ n ih => exact propagate ih (step n)
  let N := (Fintype.card ι)^3
  have success : ∃ n < N, Feasible Z (run n).u (run n).r := by
    by_contra! fail
    have ind (n : ℕ) (hn : n ≤ N) : (remaining Z μ (run n)).card + n ≤ N := by
      induction n with
      | zero => simpa [N] using (rank_bound (Z := Z) (μ := μ) (b := run 0))
      | succ n ih =>
        have hf := ih (Nat.le_of_succ_le hn)
        rcases step n with ⟨he,_⟩|⟨i,hi⟩
        · exact (fail n hn he).elim
        have hh := rank_decreases ht hz (ho n) hi
        omega
    have hpos := Finset.card_pos.mpr ⟨_,key_mem (ho N)⟩
    have hbad := ind N le_rfl
    omega
  obtain ⟨n,hn,he⟩ := success
  refine ⟨n,hn,finished (ho n) he,(ho n).2,?_⟩
  intro m hm
  induction m,hm using Nat.le_induction with
  | base => rfl
  | succ m _ ih =>
    rcases step m with ⟨_,hh⟩|⟨j,hj⟩
    · exact hh.trans ih
    rw [ih] at hj
    exact (not_lt.mpr (he j) hj.violated).elim

end Kasumi.Impact.Envelope.Quadratic
#print axioms Kasumi.Impact.Envelope.Quadratic.finished
#print axioms Kasumi.Impact.Envelope.Quadratic.step_exists
#print axioms Kasumi.Impact.Envelope.Quadratic.propagate
#print axioms Kasumi.Impact.Envelope.Quadratic.iterate
#print axioms Kasumi.Impact.Envelope.Quadratic.finite_termination
