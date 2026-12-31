import ImpactEnvelopeLocal

/-! A local combination preserving both the open cone of gradient
directions and positive directional Hessian. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {K : Set (Dual E)} {f g : E → ℝ} {p : E}

variable {δ : ℝ}

def mix (δ : ℝ) (f g : E → ℝ) (p : E) := join δ (f p) (g p)

theorem mix_smooth (hδ : 0 < δ) (hf : GoodAt K f p) (hg : GoodAt K g p) :
    ContDiffAt ℝ (⊤ : ℕ∞) (mix δ f g) p :=
  (join_smooth hδ).contDiffAt.comp p (hf.smooth.prodMk hg.smooth)

theorem mix_differential (hδ : 0 < δ) (hf : GoodAt K f p) (hg : GoodAt K g p) :
    fderiv ℝ (mix δ f g) p =
      weight δ (f p) (g p) • fderiv ℝ f p + (1-weight δ (f p) (g p)) • fderiv ℝ g p := by
  ext v
  have h := join_deriv hδ (variation (differentiable hf) v) (variation (differentiable hg) v)
  simp only [line_zero] at h
  exact (variation ((mix_smooth hδ hf hg).differentiableAt (by norm_num)) v).unique h

theorem second_join {u v : ℝ → ℝ} {t : ℝ} (hδ : 0 < δ)
    (hf : ∀ᶠ y in 𝓝 t, DifferentiableAt ℝ u y)
    (hg : ∀ᶠ y in 𝓝 t, DifferentiableAt ℝ v y)
    (hu : 0 < deriv (deriv u) t) (hv : 0 < deriv (deriv v) t) :
    0 < deriv (deriv (fun y => join δ (u y) (v y))) t := by
  have hx := (differentiableAt_of_deriv_ne_zero hu.ne').hasDerivAt
  have hy := (differentiableAt_of_deriv_ne_zero hv.ne').hasDerivAt
  let w := fun s => weight δ (u s) (v s)
  have he : deriv (fun y => join δ (u y) (v y)) =ᶠ[𝓝 t]
      (fun y => w y * deriv u y + (1-w y) * deriv v y) := by
    filter_upwards [hf,hg] with y h₁ h₂
    exact (join_deriv hδ h₁.hasDerivAt h₂.hasDerivAt).deriv
  have hw := weight_deriv hδ hf.self_of_nhds.hasDerivAt hg.self_of_nhds.hasDerivAt
  rw [he.deriv_eq,((hw.mul hx).add ((hw.const_sub 1).mul hy)).deriv]
  have hd := weight_mem hδ (u t) (v t)
  have hp := mul_nonneg (curvature_nonneg hδ (u t) (v t)) (sq_nonneg (deriv u t-deriv v t))
  have hs := mul_nonneg hd.1 hu.le
  rcases hd.2.eq_or_lt with h|h
  · rw [h] at *
    linarith only [hu,hp]
  linarith only [hs,hp,mul_pos (sub_pos.mpr h) hv]

theorem near_diff (h : GoodAt K f p) {x v : E} {t : ℝ} (ht : line x v t = p) :
    ∀ᶠ y in 𝓝 t, DifferentiableAt ℝ (fun s => f (line x v s)) y := by
  subst p
  have hc := (h.smooth.of_le (show (1 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) by norm_num)).eventually
    (by norm_num)
  filter_upwards [(line_cont x v).continuousAt.eventually hc] with y hy
  exact (hy.differentiableAt le_rfl).comp y (line_deriv x v _).differentiableAt

theorem mix_good (hc : Convex ℝ K) (hδ : 0 < δ)
    (hf : GoodAt K f p) (hg : GoodAt K g p) : GoodAt K (mix δ f g) p := by
  refine ⟨mix_smooth hδ hf hg,?_,fun x v t ht hv => second_join hδ
    (near_diff hf ht) (near_diff hg ht) (hf.positive x v t ht hv) (hg.positive x v t ht hv)⟩
  rw [mix_differential hδ hf hg]
  have hw := weight_mem hδ (f p) (g p)
  exact hc hf.gradient hg.gradient hw.1 (sub_nonneg.mpr hw.2) (add_sub_cancel _ _)

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.mix_smooth
#print axioms Kasumi.Impact.Envelope.mix_differential
#print axioms Kasumi.Impact.Envelope.second_join
#print axioms Kasumi.Impact.Envelope.near_diff
#print axioms Kasumi.Impact.Envelope.mix_good
