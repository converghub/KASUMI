import ImpactBlockingNoise

/-! A common affine optimum for every finite feasible experiment with convex
price uncertainty. The lower bound still holds under germ constraints. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Robust
open Quadratic Set
open scoped Pointwise

variable {ι : Type*} {A : ι → Reading} {t τ σ p q u v : ℝ} {r s : Quote}

variable {N : Set Quote} {B d : ℝ} {g : Quote → ℝ}

variable [Finite ι] [Nonempty ι]

theorem cost_pos (ht : 0 < t) (hn : pair τ σ ∉ range (site ∘ A))
    (h : Possible t τ σ p q A) (he : N.Nonempty) : 0 < costOf t τ σ p q A N :=
  positive (report_nonempty (states_nonempty ht hn h) he)
    (report_open states_open) (report_bounded ht)

theorem best (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hn : pair τ σ ∉ range (site ∘ A)) (h : Possible t τ σ p q A)
    (he : N.Nonempty) (hc : Convex ℝ N) :
    ∃ g : Predictor, Noisy t τ σ p q A N (predict g) (costOf t τ σ p q A N) := by
  obtain ⟨g,hg⟩ := least (report_nonempty (states_nonempty ht hn h) he)
    (report_open states_open) (report_convex (states_convex ht.le) hc) (report_bounded ht)
  exact ⟨g,(noisy_iff ht hp hq hn h).mpr hg⟩

theorem best_iff (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hn : pair τ σ ∉ range (site ∘ A)) (h : Possible t τ σ p q A)
    (he : N.Nonempty) (hc : Convex ℝ N) :
    (∃ g, Noisy t τ σ p q A N g B) ↔ costOf t τ σ p q A N ≤ B := by
  simp only [noisy_iff ht hp hq hn h]
  exact minimax (report_nonempty (states_nonempty ht hn h) he)
    (report_open states_open) (report_convex (states_convex ht.le) hc) (report_bounded ht)

theorem cost_le (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hn : pair τ σ ∉ range (site ∘ A)) (h : Possible t τ σ p q A)
    (he : N.Nonempty) (hc : Convex ℝ N) (hb : 0 ≤ B) :
    costOf t τ σ p q A N ≤ B ↔ 2*B ∉ chords (reportSet (states t τ σ p q A) N) := by
  rw [← best_iff ht hp hq hn h he hc]
  refine ⟨fun ⟨_,hg⟩ => excludes (report_open states_open) ((noisy_iff ht hp hq hn h).mp hg),?_⟩
  intro hn'
  obtain ⟨g,hg⟩ := strip (report_nonempty (states_nonempty ht hn h) he)
    (report_open states_open) (report_convex (states_convex ht.le) hc) hb hn'
  exact ⟨_,(noisy_iff ht hp hq hn h).mpr hg⟩

theorem heat_best (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q)
    {l j : ι} (hn : target A l j ∉ range (site ∘ A))
    (h : Possible t (A j).τ (A l).s p q A) (he : N.Nonempty) (hc : Convex ℝ N) :
    let c := costOf t (A j).τ (A l).s p q A N
    (∃ g : Predictor, NoisyHeat t p q A l j N (predict g) c) ∧
    ∀ B, (∃ g, NoisyHeat t p q A l j N g B) ↔ c ≤ B := by
  obtain ⟨g,hg⟩ := best ht hp hq hn h he hc
  have h0 : NoisyHeat t p q A l j N (predict (transform (-1) (A j).U g))
      (costOf t (A j).τ (A l).s p q A N) := by
    rw [heat_iff]
    have he' : (fun s => (A j).U - predict (transform (-1) (A j).U g) s) = predict g := by
      funext s
      rw [predict_transform]
      ring
    rwa [he']
  refine ⟨⟨_,h0⟩,fun B => ⟨?_,fun hb => ⟨_,fun F hF hr z hz => (h0 F hF hr z hz).trans hb⟩⟩⟩
  rintro ⟨f,hf⟩
  exact (best_iff ht hp hq hn h he hc).mp ⟨_,(heat_iff l j).mp hf⟩

omit [Nonempty ι] in
theorem local_lower (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hn : pair τ σ ∉ range (site ∘ A)) (h : Possible t τ σ p q A) (he : N.Nonempty)
    {F : Plane → ℝ} (hF : BoundedLaw t F) (hr : Reads A F)
    (hg : ∀ G, screened t (pair τ σ) p q G → Fits F G (range (site ∘ A)) →
      ∀ z ∈ N, |G (pair τ σ) - g (observe G (pair τ σ)+z)| ≤ B) :
    costOf t τ σ p q A N ≤ B := by
  apply lower (report_nonempty (states_nonempty ht hn h) he) (g := g)
  rintro ⟨u,r⟩ h1
  obtain ⟨s,h2,z,hz,rfl⟩ := in_report.mp h1
  obtain ⟨G,hG,hh,h3,h4⟩ := prescribe ht hp hq hF hr h2
  have he' := hg G hG hh z hz
  rwa [h3,h4] at he'

end Kasumi.Impact.Envelope.Blocking.Robust
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.cost_pos
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.best
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.best_iff
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.cost_le
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.heat_best
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.local_lower
