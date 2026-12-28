import Base

/-! Access model for a fixed noisy residual field. Only coordinate reads
are charged, never face values or an arbitrary linear functional. -/
noncomputable section
namespace Kasumi
open OrderLaw.Oracle (Reads reads_on path)

variable {V E : Type} [DecidableEq V] [Fintype E]

def Report (G : Net V E) (err : V → ℝ) (f : E → ℝ) (z : V → ℝ) : Prop :=
  Fits G f ∧ ∀ i, |div G f i - z i| ≤ err i

def Can (G : Net V E) (A : Finset V) (err : V → ℝ) (k : ℕ) (D : ℝ) : Prop :=
  ∃ alg : (V → ℝ) → ℝ, Reads k alg ∧
    ∀ f z, Report G err f z → |total A (div G f) - alg z| ≤ D

def estimate (A B : Finset V) (z : V → ℝ) : ℝ :=
  total (A \ B) z - total (B \ A) z

theorem cut_bound {G : Net V E} {f : E → ℝ} (hf : Fits G f) (B : Finset V) :
    |total B (div G f)| ≤ cut G B := by
  rw [divergence_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro e _
  by_cases h : G.src e ∈ B <;> by_cases j : G.dst e ∈ B <;>
    simp [h, j, hf e]

theorem estimate_reads (A B : Finset V) {k : ℕ} (h : (diff A B).card ≤ k) :
    Reads k (estimate A B) := by
  apply reads_on h
  intro z z' he
  exact congrArg₂ (· - ·)
    (Finset.sum_congr rfl (fun i hi => he i (Finset.mem_union_left _ hi)))
    (Finset.sum_congr rfl (fun i hi => he i (Finset.mem_union_right _ hi)))

theorem estimate_error (A B : Finset V) {G : Net V E} {err z : V → ℝ} {f : E → ℝ}
    (h : Report G err f z) : |total A (div G f) - estimate A B z| ≤ price G A B err := by
  have aux (C : Finset V) :
      |total C (div G f) - total C z| ≤ ∑ i ∈ C, err i := by
    unfold total
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => h.2 i))
  have iden : total A (div G f) - estimate A B z =
      total B (div G f) +
      ((total (A \ B) (div G f) - total (A \ B) z) -
       (total (B \ A) (div G f) - total (B \ A) z)) := by
    unfold estimate total
    linarith only [Finset.sum_sdiff_sub_sum_sdiff (s₂ := A) (s₁ := B) (f := div G f)]
  have hd : Disjoint (A \ B) (B \ A) :=
    Finset.disjoint_left.mpr (fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₁).2 (Finset.mem_sdiff.mp h₂).1)
  rw [iden, price, diff, Finset.sum_union hd]
  refine (abs_add_le _ _).trans (add_le_add (cut_bound h.1 _) ?_)
  exact (abs_sub _ _).trans (add_le_add (aux _) (aux _))

theorem price_attainable (G : Net V E) (A B : Finset V) (err : V → ℝ) {k : ℕ}
    (h : (diff A B).card ≤ k) {D : ℝ} (hD : price G A B err ≤ D) : Can G A err k D :=
  ⟨estimate A B, estimate_reads A B h, fun _ _ hz => (estimate_error A B hz).trans hD⟩

/-- A feasible flow invisible within the error bars can be presented as
zero on every coordinate probed along the all-zero path. -/
theorem invisible {G : Net V E} {err : V → ℝ} (he : ∀ i, 0 ≤ err i) {S : Finset V}
    {f : E → ℝ} (hf : Fits G f) (hs : ∀ i ∈ S, |div G f i| ≤ err i) :
    ∃ z : V → ℝ, Report G err f z ∧ ∀ i ∈ S, z i = 0 := by
  refine ⟨fun i => if i ∈ S then 0 else div G f i, ⟨hf, ?_⟩, fun i hi => if_pos hi⟩
  intro i
  by_cases hi : i ∈ S
  · simpa only [if_pos hi, sub_zero] using hs i hi
  · simpa only [if_neg hi, sub_self, abs_zero] using he i

theorem reverse_report {G : Net V E} {err z : V → ℝ} {f : E → ℝ} (h : Report G err f z) :
    Report G err (-f) (-z) ∧ ∀ A, total A (div G (-f)) = - total A (div G f) := by
  have hd : ∀ i, div G (-f) i = -div G f i := by
    intro i
    unfold div
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro e _
    simp only [Pi.neg_apply]
    split_ifs <;> ring
  refine ⟨⟨fun e => by simpa using h.1 e, ?_⟩, ?_⟩
  · intro i
    rw [hd, Pi.neg_apply, neg_sub_neg, abs_sub_comm]
    exact h.2 i
  · intro A
    simp only [total, hd, Finset.sum_neg_distrib]

end Kasumi
