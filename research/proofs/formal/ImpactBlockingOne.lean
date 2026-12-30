import ImpactBlockingChannel

/-! Exact or noisy scalar heat sensing. A single exact linear sensor needs at
most five auxiliary sites. The shock endpoints fix the query and the offset
of the readout, and can be kept in addition. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Robust
open Quadratic Set
open scoped Pointwise

variable {ι : Type*} {A : ι → Reading} {t τ σ p q u v : ℝ} {r s : Quote}

variable {N : Set Quote} {B d : ℝ} {g : Quote → ℝ}

variable {a b : ℝ} {E : Set ℝ} {f : ℝ → ℝ} {l j : ι}

def OneHeat (t p q : ℝ) (A : ι → Reading) (l j : ι) (a b : ℝ)
    (E : Set ℝ) (f : ℝ → ℝ) (B : ℝ) :=
  ∀ F, screened t (target A l j) p q F → Reads A F → ∀ e ∈ E,
    |dissipation A l j F - f (channel a b (observe F (target A l j))+e)| ≤ B

theorem one_heat_iff : OneHeat t p q A l j a b E f B ↔
    One t (A j).τ (A l).s p q A a b E (fun y => (A j).U - f y) B := by
  constructor
  · intro h F hF hr e he
    have hh := h F hF hr e he
    rw [dissipation,(hr j).1,target,abs_le] at hh
    dsimp only
    exact abs_le.mpr ⟨by linarith only [hh.2],by linarith only [hh.1]⟩
  intro h F hF hr e he
  have hh := abs_le.mp (h F hF hr e he)
  dsimp only at hh
  rw [dissipation,(hr j).1,target,abs_le]
  exact ⟨by linarith only [hh.2],by linarith only [hh.1]⟩

theorem exact_readout :
    OneHeat t p q A l j a b {0} f B ↔ HeatRisk t p q A l j (f ∘ channel a b) B := by
  simp only [OneHeat,HeatRisk,mem_singleton_iff,forall_eq,add_zero,Function.comp_apply]

theorem kernel_image (hab : a ≠ 0 ∨ b ≠ 0) :
    LinearMap.toSpanSingleton ℝ Quote ((b,-a) : Quote) '' univ = channel a b ⁻¹' {0} := by
  ext s
  constructor
  · rintro ⟨x,_,rfl⟩
    change a*(x*b)+b*(x*(-a)) = 0
    ring
  intro hs
  change a*s.1+b*s.2 = 0 at hs
  rcases hab with ha|hb
  · refine ⟨-s.2/a,mem_univ _,?_⟩
    apply Prod.ext
    · change -s.2/a*b = s.1
      field_simp
      linarith
    change -s.2/a*(-a) = s.2
    field_simp
  refine ⟨s.1/b,mem_univ _,?_⟩
  apply Prod.ext
  · change s.1/b*b = s.1
    field_simp
  change s.1/b*(-a) = s.2
  field_simp
  linarith

variable [Finite ι] [Nonempty ι]

theorem scalar_heat (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hn : target A l j ∉ range (site ∘ A)) (h : Possible t (A j).τ (A l).s p q A)
    (hab : a ≠ 0 ∨ b ≠ 0) (he : E.Nonempty) (hc : Convex ℝ E) :
    let B := costOf t (A j).τ (A l).s p q A ((channel a b) ⁻¹' E)
    (∃ c k, OneHeat t p q A l j a b E (fun y => c+k*y) B) ∧
    ∀ x, (∃ f, OneHeat t p q A l j a b E f x) ↔ B ≤ x := by
  obtain ⟨⟨c,k,hg⟩,hh⟩ := scalar_optimal ht hp hq hn h hab he hc
  have hs : OneHeat t p q A l j a b E (fun y => (A j).U-c+(-k)*y)
      (costOf t (A j).τ (A l).s p q A (channel a b ⁻¹' E)) := by
    rw [one_heat_iff,show (fun y => (A j).U-((A j).U-c+(-k)*y)) = fun y => c+k*y by
      funext y; ring]
    exact hg
  refine ⟨⟨_,_,hs⟩,fun x => ⟨?_,fun hx =>
    ⟨fun y => (A j).U-c+(-k)*y,fun F hF hr e hz => (hs F hF hr e hz).trans hx⟩⟩⟩
  rintro ⟨f,hf⟩
  exact (hh x).mp ⟨_,one_heat_iff.mp hf⟩

theorem five_readings (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hn : pair τ σ ∉ range (site ∘ A)) (h : Possible t τ σ p q A)
    (hab : a ≠ 0 ∨ b ≠ 0) :
    let N := channel a b ⁻¹' {0}
    let B := costOf t τ σ p q A N
    ∃ f : Fin 5 → ι, costOf t τ σ p q (A ∘ f) N = B ∧
      ∃ c k, One t τ σ p q (A ∘ f) a b {0} (fun y => c+k*y) B ∧
        One t τ σ p q A a b {0} (fun y => c+k*y) B := by
  have hh := compressed (m := 5) (L := LinearMap.toSpanSingleton ℝ Quote ((b,-a) : Quote))
    ht hp hq hn h univ_nonempty convex_univ (Or.inl (by rw [Module.finrank_self]))
  rw [kernel_image hab] at hh
  obtain ⟨f,hf,g,h1,h2⟩ := hh
  have he := project_risk hab h1
  have he' := project_risk hab h2
  rw [readout] at he he'
  exact ⟨f,hf,_,_,he,he'⟩

end Kasumi.Impact.Envelope.Blocking.Robust
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.one_heat_iff
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.exact_readout
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.kernel_image
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.scalar_heat
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.five_readings
