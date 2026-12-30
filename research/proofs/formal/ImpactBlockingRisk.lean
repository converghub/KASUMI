import ImpactBlockingPredictor

/-! Exact minimax error with perfect pressure and temperature readings at the
hidden state. No continuity assumption on competing estimators is required. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking
open Quadratic Set

variable {ι : Type*} {A : ι → Reading} {t τ σ p q u v : ℝ} {r s : Quote}

variable {b : ℝ} {w : Weights (Cut ι)} {F : Plane → ℝ}

def Risk (t τ σ p q : ℝ) (A : ι → Reading) (g : Quote → ℝ) (b : ℝ) :=
  ∀ F, screened t (pair τ σ) p q F → Reads A F →
    |F (pair τ σ) - g (observe F (pair τ σ))| ≤ b

def GermRisk (t τ σ p q : ℝ) (A : ι → Reading) (F : Plane → ℝ) (g : Quote → ℝ) (b : ℝ) :=
  ∀ G, screened t (pair τ σ) p q G → Fits F G (range (site ∘ A)) →
    |G (pair τ σ) - g (observe G (pair τ σ))| ≤ b

theorem sharp_upper (ht : 0 < t) (h : Stationary (width t τ σ p q A) u r w)
    (hn : pair τ σ ∉ range (site ∘ A)) (hf : screened t (pair τ σ) p q F) (hr : Reads A F) :
    let s := observe F (pair τ σ)
    |F (pair τ σ) - predict (predictor t τ σ p q A w) s| + t/2*normSq (s-r) < u/2 := by
  dsimp only
  linarith only [estimate ht h (observed_rows ht hn hf hr)]

theorem affine_upper (ht : 0 < t) (h : Stationary (width t τ σ p q A) u r w)
    (hn : pair τ σ ∉ range (site ∘ A)) :
    Risk t τ σ p q A (predict (predictor t τ σ p q A w)) (u/2) := by
  intro F hF hr
  have he := sharp_upper ht h hn hF hr
  exact (le_add_of_nonneg_right (mul_nonneg (half_pos ht).le
    (Quadratic.norm_nonneg _))).trans he.le

theorem on_germs {g : Quote → ℝ} (hr : Reads A F)
    (h : Risk t τ σ p q A g b) : GermRisk t τ σ p q A F g b :=
  fun G hG he => h G hG (reads_fits hr he)

variable [Finite ι] [Nonempty ι]

theorem local_lower (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hf : BoundedLaw t F) (hr : Reads A F) (h : Stationary (width t τ σ p q A) u r w)
    (hu : 0 < u) {g : Quote → ℝ} (hb : GermRisk t τ σ p q A F g b) : u/2 ≤ b := by
  by_contra! hlt
  have hd : max 0 (2*b) < u := max_lt hu (by linarith)
  obtain ⟨G,H,hG,hH,hg,hh,he,hgap⟩ :=
    indistinguishable ht hp hq hf hr ((spectrum ht h _).mpr hd) (le_max_left _ _)
  have h1 := (abs_le.mp (hb G hG hg)).1
  have h2 := (abs_le.mp (hb H hH hh)).2
  rw [he] at h1
  linarith only [h1,h2,hgap,le_max_right (0:ℝ) (2*b)]

theorem minimax_local (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hf : BoundedLaw t F) (hr : Reads A F) (hn : pair τ σ ∉ range (site ∘ A))
    (h : Stationary (width t τ σ p q A) u r w) (hu : 0 < u) :
    (∃ g, GermRisk t τ σ p q A F g b) ↔ u/2 ≤ b := by
  refine ⟨fun ⟨_,hb⟩ => local_lower ht hp hq hf hr h hu hb,fun hb => ?_⟩
  exact ⟨_,on_germs hr (fun G hG hg => (affine_upper ht h hn G hG hg).trans hb)⟩

theorem minimax (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : FitsTable t A) (hn : pair τ σ ∉ range (site ∘ A))
    (h : Stationary (width t τ σ p q A) u r w) (hu : 0 < u) :
    (∃ g, Risk t τ σ p q A g b) ↔ u/2 ≤ b := by
  obtain ⟨F,hF,hr⟩ := tight_table ht ha
  refine ⟨fun ⟨_,hb⟩ => local_lower ht hp hq hF hr h hu (on_germs hr hb),fun hb => ?_⟩
  exact ⟨_,fun G hG hg => (affine_upper ht h hn G hG hg).trans hb⟩

end Kasumi.Impact.Envelope.Blocking
#print axioms Kasumi.Impact.Envelope.Blocking.sharp_upper
#print axioms Kasumi.Impact.Envelope.Blocking.affine_upper
#print axioms Kasumi.Impact.Envelope.Blocking.on_germs
#print axioms Kasumi.Impact.Envelope.Blocking.local_lower
#print axioms Kasumi.Impact.Envelope.Blocking.minimax_local
#print axioms Kasumi.Impact.Envelope.Blocking.minimax
