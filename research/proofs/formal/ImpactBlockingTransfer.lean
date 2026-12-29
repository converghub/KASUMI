import ImpactBlockingRisk

/-! Linear readouts of the reversible and irreversible energy increments inherit
the same optimal estimator, with the exact factor given by the coefficient gap. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking
open Quadratic Set

variable {ι : Type*} {A : ι → Reading} {t τ σ p q u v : ℝ} {r s : Quote}

variable {c a B : ℝ} {w : Weights (Cut ι)}

def AffineRisk (t τ σ p q : ℝ) (A : ι → Reading) (a c : ℝ) (g : Quote → ℝ) (B : ℝ) :=
  ∀ F, screened t (pair τ σ) p q F → Reads A F →
    |a*F (pair τ σ)+c - g (observe F (pair τ σ))| ≤ B

def transform (a c : ℝ) (g : Predictor) : Predictor :=
  ⟨a*g.offset+c,a*g.pressure,a*g.temperature⟩

theorem predict_transform (a c : ℝ) (g : Predictor) (s : Quote) :
    predict (transform a c g) s = a*predict g s+c := by
  unfold predict transform
  dsimp only
  ring

theorem transfer (a c : ℝ) {g : Predictor} (h : Risk t τ σ p q A (predict g) B) :
    AffineRisk t τ σ p q A a c (predict (transform a c g)) (|a| * B) := by
  intro F hF hr
  rw [predict_transform,add_sub_add_right_eq_sub,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (h F hF hr) (abs_nonneg _)

variable [Finite ι] [Nonempty ι]

theorem affine_minimax (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : FitsTable t A) (hn : pair τ σ ∉ range (site ∘ A))
    (h : Stationary (width t τ σ p q A) u r w) (hu : 0 < u) (a c : ℝ) :
    (∃ g, AffineRisk t τ σ p q A a c g B) ↔ |a| * (u/2) ≤ B := by
  constructor
  · rintro ⟨g,hg⟩
    by_cases he : a = 0
    · obtain ⟨F,hF,hr⟩ := (realization ht hp hq ha hn).mpr ((decision ht h).mpr hu)
      rw [he,abs_zero,zero_mul]
      exact (abs_nonneg _).trans (hg F hF hr)
    rw [mul_comm,← le_div_iff₀ (abs_pos.mpr he)]
    apply (minimax ht hp hq ha hn h hu).mp
    refine ⟨fun s => (g s-c)/a,fun F hF hr => ?_⟩
    rw [le_div_iff₀ (abs_pos.mpr he),← abs_mul]
    convert hg F hF hr using 2
    dsimp only
    field_simp
    ring
  intro hb
  exact ⟨_,fun F hF hr => (transfer a c (affine_upper ht h hn) F hF hr).trans hb⟩

variable {l j : ι}

def HeatRisk (t p q : ℝ) (A : ι → Reading) (l j : ι) (g : Quote → ℝ) (B : ℝ) :=
  ∀ F, screened t (target A l j) p q F → Reads A F →
    |dissipation A l j F - g (observe F (target A l j))| ≤ B

omit [Finite ι] [Nonempty ι] in
theorem heat_to_affine (g : Quote → ℝ) :
    HeatRisk t p q A l j g B ↔
      AffineRisk t (A j).τ (A l).s p q A (-1) (A j).U g B := by
  have he (F : Plane → ℝ) (hr : Reads A F) :
      dissipation A l j F = -1*F (target A l j)+(A j).U := by
    rw [dissipation,(hr j).1]
    ring
  constructor
  · intro h F hF hr
    have hh := h F hF hr
    rw [he F hr] at hh
    exact hh
  intro h F hF hr
  rw [he F hr]
  exact h F hF hr

theorem heat_minimax (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : FitsTable t A) (hn : target A l j ∉ range (site ∘ A))
    (h : Stationary (width t (A j).τ (A l).s p q A) u r w) (hu : 0 < u) :
    (∃ g, HeatRisk t p q A l j g B) ↔ u/2 ≤ B := by
  simp only [heat_to_affine,affine_minimax ht hp hq ha hn h hu,abs_neg,abs_one,one_mul]

end Kasumi.Impact.Envelope.Blocking
#print axioms Kasumi.Impact.Envelope.Blocking.predict_transform
#print axioms Kasumi.Impact.Envelope.Blocking.transfer
#print axioms Kasumi.Impact.Envelope.Blocking.affine_minimax
#print axioms Kasumi.Impact.Envelope.Blocking.heat_to_affine
#print axioms Kasumi.Impact.Envelope.Blocking.heat_minimax
