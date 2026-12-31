import ImpactBlockingJoint

/-! Subfield arithmetic suffices for the complete optimal predictor. A four-site
summary preserves the optimum and supplies a predictor for the original data. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking
open Quadratic Set

variable {ι : Type*} {A : ι → Reading} {t τ σ p q u v : ℝ} {r s : Quote}

variable {K : Subfield ℝ} {w : Weights (Cut ι)}

def predictorOver (K : Subfield ℝ) (g : Predictor) :=
  g.offset ∈ K ∧ g.pressure ∈ K ∧ g.temperature ∈ K

theorem weighted_in {f : Cut ι → ℝ} (hw : weightOver K w) (hf : ∀ i, f i ∈ K) :
    weighted w f ∈ K :=
  K.add_mem (K.add_mem (K.mul_mem hw.1 (hf _)) (K.mul_mem hw.2.1 (hf _)))
    (K.mul_mem hw.2.2 (hf _))

theorem difference_in (hk : Input K t τ σ p q A) {π : Quadratic.Row → ℝ}
    (hπ : ∀ z, rowOver K z → π z ∈ K) (i : Cut ι) : difference t τ σ A π i ∈ K := by
  rcases i with ⟨i,j⟩|b
  · exact K.sub_mem (hπ _ (rows_in hk (.inl (j,true)))) (hπ _ (rows_in hk (.inl (i,false))))
  exact K.zero_mem

theorem predictor_in (hk : Input K t τ σ p q A) (hw : weightOver K w) :
    predictorOver K (predictor t τ σ p q A w) := by
  have hd (i : Cut ι) := (width_in hk i).2.1
  have he : -2*mass (width t τ σ p q A) w ∈ K :=
    K.mul_mem (K.neg_mem (two_mem K)) (weighted_in hw hd)
  exact ⟨K.div_mem (weighted_in hw (difference_in hk (fun _ h => h.1))) he,
    K.div_mem (weighted_in hw (difference_in hk (fun _ h => h.2.2.1))) he,
    K.div_mem (weighted_in hw (difference_in hk (fun _ h => h.2.2.2.1))) he⟩

theorem risk_monotone {κ : Type*} {g : Quote → ℝ} {b : ℝ} {f : κ → ι}
    (h : Risk t τ σ p q (A ∘ f) g b) : Risk t τ σ p q A g b :=
  fun F hF hr => h F hF (subreads f hr)

theorem four_over [Finite ι] [Nonempty ι] (hk : Input K t τ σ p q A) (ht : 0 < t)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : FitsTable t A) (hn : pair τ σ ∉ range (site ∘ A))
    (h0 : Possible t τ σ p q A) :
    ∃ (u : ℝ) (r : Quote) (f : Fin 4 → ι) (w : Weights (Cut (Fin 4))),
    let B := A ∘ f
    let g := predictor t τ σ p q B w
    0 < u ∧ u ∈ K ∧ quoteOver K r ∧ weightOver K w ∧ predictorOver K g ∧
      Stationary (width t τ σ p q B) u r w ∧
      Risk t τ σ p q B (predict g) (u/2) ∧ Risk t τ σ p q A (predict g) (u/2) ∧
      (∀ b, (∃ g, Risk t τ σ p q B g b) ↔ u/2 ≤ b) ∧
      (∀ b, (∃ g, Risk t τ σ p q A g b) ↔ u/2 ≤ b) := by
  obtain ⟨u,r,w,h,hu',hr,_⟩ := peak_over hk ht
  have hu := (decision ht h).mp (enters ht hn h0)
  obtain ⟨I,B,he,hc,hb⟩ := helly ht.le (mt (spectrum ht h u).mp (lt_irrefl u))
  obtain ⟨f,hf⟩ := pad he (show I.card ≤ 4 by omega)
  obtain ⟨c,hc,hw⟩ := saved_over hk hf hb h.feasible hr
  have hg := affine_upper ht hc (hidden_sub f hn)
  refine ⟨u,r,f,c,hu,hu',hr,hw,predictor_in (subinput f hk) hw,hc,hg,
    risk_monotone hg,?_,fun _ => minimax ht hp hq ha hn h hu⟩
  intro b
  refine ⟨fun ⟨_,he⟩ => (minimax ht hp hq ha hn h hu).mp ⟨_,risk_monotone he⟩,?_⟩
  intro hlt
  exact ⟨_,fun F hF hf => (hg F hF hf).trans hlt⟩

end Kasumi.Impact.Envelope.Blocking
#print axioms Kasumi.Impact.Envelope.Blocking.weighted_in
#print axioms Kasumi.Impact.Envelope.Blocking.difference_in
#print axioms Kasumi.Impact.Envelope.Blocking.predictor_in
#print axioms Kasumi.Impact.Envelope.Blocking.risk_monotone
#print axioms Kasumi.Impact.Envelope.Blocking.four_over
