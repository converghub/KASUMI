import ImpactBlockingSummary

/-! A scalar sensor can mix pressure and temperature in any nonzero
proportion. Lift its reading to the price plane using a linear section.
The full inverse image of its error set then gives exactly the same risk. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Robust
open Quadratic Set
open scoped Pointwise

variable {ι : Type*} {A : ι → Reading} {t τ σ p q u v : ℝ} {r s : Quote}

variable {N : Set Quote} {B d : ℝ} {g : Quote → ℝ}

variable {a b : ℝ} {E : Set ℝ} {f : ℝ → ℝ}

def channel (a b : ℝ) : Quote →ₗ[ℝ] ℝ :=
  a • LinearMap.fst ℝ ℝ ℝ + b • LinearMap.snd ℝ ℝ ℝ

def inject (a b : ℝ) (y : ℝ) : Quote :=
  (a*y/(a^2+b^2),b*y/(a^2+b^2))

def One (t τ σ p q : ℝ) (A : ι → Reading) (a b : ℝ)
    (E : Set ℝ) (f : ℝ → ℝ) (B : ℝ) :=
  ∀ F, screened t (pair τ σ) p q F → Reads A F → ∀ e ∈ E,
    |F (pair τ σ) - f (channel a b (observe F (pair τ σ))+e)| ≤ B

theorem projects (h : a ≠ 0 ∨ b ≠ 0) (y : ℝ) : channel a b (inject a b y) = y := by
  have h0 : 0 < a^2+b^2 := by rcases h with h|h <;> positivity
  change a*(a*y/(a^2+b^2)) + b*(b*y/(a^2+b^2)) = y
  field_simp
  ring

theorem preimage_nonempty (h : a ≠ 0 ∨ b ≠ 0) (he : E.Nonempty) :
    ((channel a b) ⁻¹' E).Nonempty := by
  obtain ⟨y,hy⟩ := he
  exact ⟨inject a b y,show channel a b _ ∈ E by rwa [projects h]⟩

theorem lift_risk (hf : One t τ σ p q A a b E f B) :
    Noisy t τ σ p q A ((channel a b) ⁻¹' E) (f ∘ channel a b) B := by
  intro F hF hr z hz
  rw [Function.comp_apply,map_add]
  exact hf F hF hr _ hz

theorem project_risk (h : a ≠ 0 ∨ b ≠ 0)
    (hg : Noisy t τ σ p q A ((channel a b) ⁻¹' E) g B) :
    One t τ σ p q A a b E (g ∘ inject a b) B := by
  intro F hF hr e he
  let s := observe F (pair τ σ)
  let z := inject a b (channel a b s + e) - s
  have hz : channel a b z ∈ E := by
    unfold z
    rw [map_sub,projects h,add_sub_cancel_left]
    exact he
  have hh := hg F hF hr z hz
  change |F (pair τ σ) - g (s+(inject a b (channel a b s+e)-s))| ≤ B at hh
  rwa [add_sub_cancel] at hh

theorem readout (a b : ℝ) (g : Predictor) :
    predict g ∘ inject a b =
      fun y => g.offset + ((a*g.pressure+b*g.temperature)/(a^2+b^2))*y := by
  funext y
  simp only [Function.comp_apply,inject,predict,div_eq_mul_inv]
  ring

variable [Finite ι] [Nonempty ι]

theorem scalar_optimal (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hn : pair τ σ ∉ range (site ∘ A)) (h : Possible t τ σ p q A)
    (hab : a ≠ 0 ∨ b ≠ 0) (he : E.Nonempty) (hc : Convex ℝ E) :
    let B := costOf t τ σ p q A ((channel a b) ⁻¹' E)
    (∃ c k, One t τ σ p q A a b E (fun y => c+k*y) B) ∧
    ∀ x, (∃ f, One t τ σ p q A a b E f x) ↔ B ≤ x := by
  have he' := preimage_nonempty hab he
  have hc' := hc.linear_preimage (channel a b)
  obtain ⟨g,hg⟩ := best ht hp hq hn h he' hc'
  have hh := project_risk hab hg
  rw [readout] at hh
  refine ⟨⟨_,_,hh⟩,fun x => ⟨?_,fun hx =>
    ⟨fun y => g.offset + ((a*g.pressure+b*g.temperature)/(a^2+b^2))*y,fun F hF hr e hz => (hh F hF hr e hz).trans hx⟩⟩⟩
  rintro ⟨f,hf⟩
  exact (best_iff ht hp hq hn h he' hc').mp ⟨_,lift_risk hf⟩

end Kasumi.Impact.Envelope.Blocking.Robust
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.projects
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.preimage_nonempty
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.lift_risk
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.project_risk
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.readout
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.scalar_optimal
