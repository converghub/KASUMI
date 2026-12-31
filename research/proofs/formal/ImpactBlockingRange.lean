import ImpactBlockingRisk

/-! Pointwise necessary and sufficient conditions on every estimator.
A strict conditional interval closes at both ends in the error test. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking
open Quadratic Set

variable {ι : Type*} {A : ι → Reading} {t τ σ p q u v : ℝ} {r s : Quote}

variable {B : ℝ} {g : Quote → ℝ}

theorem interval_error {x y z b : ℝ} (h : x < y) :
    (∀ u ∈ Ioo x y, |u-z| ≤ b) ↔ y-b ≤ z ∧ z ≤ x+b := by
  constructor
  · intro he
    constructor
    · by_contra! h1
      obtain ⟨u,hu,hu'⟩ := exists_between (max_lt h (show z+b < y by linarith))
      have h2 := lt_of_le_of_lt (le_max_right _ _) hu
      have h3 := (abs_le.mp (he u ⟨lt_of_le_of_lt (le_max_left _ _) hu,hu'⟩)).2
      linarith
    by_contra! h1
    obtain ⟨u,hu,hu'⟩ := exists_between (lt_min h (show x < z-b by linarith))
    have h2 := lt_of_lt_of_le hu' (min_le_right _ _)
    have h3 := (abs_le.mp (he u ⟨hu,lt_of_lt_of_le hu' (min_le_left _ _)⟩)).1
    linarith
  rintro ⟨h1,h2⟩ u ⟨h3,h4⟩
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem risk_iff [Finite ι] [Nonempty ι] (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : FitsTable t A) (hn : pair τ σ ∉ range (site ∘ A)) :
    Risk t τ σ p q A g B ↔
    ∀ s i j, Minima t τ σ A s i j → p < s.1 → q < s.2 →
      0 < low t τ σ A s i + high t τ σ A s j →
      high t τ σ A s j - B ≤ g s ∧ g s ≤ -low t τ σ A s i + B := by
  constructor
  · intro h s i j hm h1 h2 h3
    obtain ⟨F,hF,hr⟩ := tight_table ht ha
    apply (interval_error (show -low t τ σ A s i < high t τ σ A s j by linarith)).mp
    intro u hu
    obtain ⟨G,hG,hg,rfl,rfl⟩ := (conditional ht hp hq hF hr hn hm).mpr ⟨h1,h2,hu⟩
    exact h G hG (reads_fits hr hg)
  intro h F hF hr
  obtain ⟨i,j,hm⟩ := minima t τ σ A (observe F (pair τ σ))
  obtain ⟨h1,h2,h3⟩ := (open_sensor hm).mp (observed_rows ht hn hF hr)
  have he := h3.1.trans h3.2
  exact (interval_error he).mpr (h _ i j hm h1 h2 (by linarith)) _ h3

end Kasumi.Impact.Envelope.Blocking
#print axioms Kasumi.Impact.Envelope.Blocking.interval_error
#print axioms Kasumi.Impact.Envelope.Blocking.risk_iff
