import ImpactBlockingScores

/-! A width certificate need not inspect the Cartesian product. Check one nominated
minimum in each cost column and the two price floors. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking
open Quadratic Set

open Receipt

variable {n : ℕ} {D t p q : ℤ} {data : List Receipt.Row} {l r : Fin data.length}

def minScan (V : Surd.Cut n → Surd.Coeffs) (w : Trial) (i j : Fin n) : Bool :=
  let test := fun k => score w (V k)
  let m := test (.inl (i,j))
  decide (0 ≤ m ∧ 0 ≤ test (.inr false) ∧ 0 ≤ test (.inr true) ∧
    ∀ k, m ≤ test (.inl (k,j)) ∧ m ≤ test (.inl (i,k)))

variable {X : Fin n → Reading} {τ σ a b c d : ℝ} {s : Quote}
  {V : Surd.Cut n → Surd.Coeffs} {w : Trial} {i j : Fin n}

theorem minima_from_rows (a τ σ b c : ℝ) (X : Fin n → Reading) (d : ℝ) (s : Quote)
    (i j : Fin n) :
    let Z := width a τ σ b c X
    let test := fun k => eval (Z k) d s
    let m := test (.inl (i,j))
    (0 ≤ m ∧ 0 ≤ test (.inr false) ∧ 0 ≤ test (.inr true) ∧
      ∀ k, m ≤ test (.inl (k,j)) ∧ m ≤ test (.inl (i,k))) ↔
    Minima a τ σ X s i j ∧ Feasible Z d s := by
  dsimp only
  simp only [pair_eval,sub_nonneg,sub_le_sub_iff_right,add_le_add_iff_right,add_le_add_iff_left,
    threshold_eval.1,threshold_eval.2]
  constructor
  · rintro ⟨h1,h2,h3,h4⟩
    have hm : Minima a τ σ X s i j := ⟨fun k => (h4 k).1,fun k => (h4 k).2⟩
    exact ⟨hm,(closed_width hm).mpr ⟨h2,h3,h1⟩⟩
  rintro ⟨hm,he⟩
  obtain ⟨h1,h2,h3⟩ := (closed_width hm).mp he
  exact ⟨h3,h1,h2,fun k => ⟨hm.left k,hm.right k⟩⟩

theorem min_scan_iff (hD : 0 < D) (hw : 0 < w.E)
    (hv : ∀ k, Surd.Encodes D (V k) (width a τ σ b c X k)) :
    minScan V w i j = true ↔
    Minima a τ σ X (prices w) i j ∧
      Feasible (width a τ σ b c X) (value w.E w.U) (prices w) := by
  simp only [minScan,decide_eq_true_eq,score_nonneg hD hw (hv _),
    score_order hD hw (hv _) (hv _)]
  exact minima_from_rows _ _ _ _ _ _ _ _ _ _

end Kasumi.Impact.Envelope.Blocking
#print axioms Kasumi.Impact.Envelope.Blocking.minima_from_rows
#print axioms Kasumi.Impact.Envelope.Blocking.min_scan_iff
