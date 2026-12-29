import ImpactProxShift
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Inversion and transport of both derivatives along the signed gradient shift. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {K : Set (Dual E)} {f : E → ℝ} {p : E} {t : ℝ}

variable {a : ℝ} {g : E → ℝ} {r : E → E}

theorem prox_strict_equiv (hs : ContDiffAt ℝ (⊤ : ℕ∞) f p) (hr : ProxRegular a f p) :
    ∃ A : E ≃L[ℝ] E, HasStrictFDerivAt (proxShift a f) (A : E →L[ℝ] E) p := by
  have hb := prox_linear_bijective hr
  let A := ContinuousLinearEquiv.ofBijective (proxLinear a f p)
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  refine ⟨A, ?_⟩
  exact (prox_smooth_shift hs a).hasStrictFDerivAt' (prox_deriv_shift hs a) (by norm_num)

theorem prox_smooth_inverse (hs : ContDiffAt ℝ (⊤ : ℕ∞) f p) (hr : ProxRegular a f p)
    (hl : ∀ᶠ y in 𝓝 p, r (proxShift a f y) = y) :
    ContDiffAt ℝ (⊤ : ℕ∞) r (proxShift a f p) := by
  obtain ⟨A, hA⟩ := prox_strict_equiv hs hr
  have he := hA.localInverse_apply_image
  have hi : ContDiffAt ℝ (⊤ : ℕ∞) (hA.localInverse (proxShift a f) A p) (proxShift a f p) := by
    apply (hA.toPartialHomeomorph _).contDiffAt_symm
      (f₀' := A) hA.image_mem_toPartialHomeomorph_target
    · convert hA.hasFDerivAt
    · convert prox_smooth_shift hs a
  exact hi.congr_of_eventuallyEq (hA.localInverse_unique hl)

theorem prox_transport (hs : ContDiffAt ℝ (⊤ : ℕ∞) f p) (hr : ProxRegular a f p)
    (hl : ∀ᶠ y in 𝓝 p, r (proxShift a f y) = y) :
    ContDiffAt ℝ (⊤ : ℕ∞) (proxLift a f ∘ r) (proxShift a f p) ∧
    fderiv ℝ (proxLift a f ∘ r) (proxShift a f p) = fderiv ℝ f p := by
  have hg : ContDiffAt ℝ (⊤ : ℕ∞) (proxLift a f ∘ r) (proxShift a f p) := by
    refine ContDiffAt.comp _ ?_ (prox_smooth_inverse hs hr hl)
    rw [hl.self_of_nhds]
    exact prox_smooth_lift hs a
  refine ⟨hg, ?_⟩
  have he : (proxLift a f ∘ r) ∘ proxShift a f =ᶠ[𝓝 p] proxLift a f :=
    hl.mono fun _ h => congrArg (proxLift a f) h
  have hd := ((hg.differentiableAt (by norm_num)).hasFDerivAt.comp p (prox_deriv_shift hs a))
  have hc := hd.unique ((prox_deriv_lift hs a).congr_of_eventuallyEq he)
  ext w
  obtain ⟨v, rfl⟩ := (prox_linear_bijective hr).2 w
  exact DFunLike.congr_fun hc v

theorem prox_transport_hessian (hs : ContDiffAt ℝ (⊤ : ℕ∞) f p)
    (hg : ContDiffAt ℝ (⊤ : ℕ∞) g (proxShift a f p))
    (he : ∀ᶠ y in 𝓝 p, fderiv ℝ g (proxShift a f y) = fderiv ℝ f y) (v : E) :
    proxH g (proxShift a f p) (proxLinear a f p v) = proxH f p v := by
  have hd := ((prox_smooth_grad hg).differentiableAt (by norm_num)).hasFDerivAt.comp p
    (prox_deriv_shift hs a)
  have hen : proxGrad g ∘ proxShift a f =ᶠ[𝓝 p] proxGrad f :=
    he.mono fun _ h => congrArg vector h
  have hf := ((prox_smooth_grad hs).differentiableAt (by norm_num)).hasFDerivAt
  exact DFunLike.congr_fun (hd.unique (hf.congr_of_eventuallyEq hen)) v

theorem prox_transport_good (hf : GoodAt K f p) (hr : ProxRegular a f p)
    (hb : ∀ v : E, v ≠ 0 → 0 < ⟪proxH f p v, proxLinear a f p v⟫)
    (hg : ContDiffAt ℝ (⊤ : ℕ∞) g (proxShift a f p))
    (he : ∀ᶠ y in 𝓝 p, fderiv ℝ g (proxShift a f y) = fderiv ℝ f y) :
    GoodAt K g (proxShift a f p) := by
  refine ⟨hg, he.self_of_nhds.symm ▸ hf.gradient, ?_⟩
  intro x w s hx hw
  obtain ⟨v, rfl⟩ := (prox_linear_bijective hr).2 w
  rw [prox_line_second hg hx, prox_transport_hessian hf.smooth hg he]
  exact hb v (fun hv => hw (by rw [hv, map_zero]))

theorem prox_transport_tight (ht : 0 < t) (hf : GoodAt K f p)
    (hg : ContDiffAt ℝ (⊤ : ℕ∞) g (proxShift t f p))
    (he : ∀ᶠ y in 𝓝 p, fderiv ℝ g (proxShift t f y) = fderiv ℝ f y) :
    TightAt t K g (proxShift t f p) := by
  have hr := prox_forward_regular ht hf
  refine ⟨prox_transport_good hf hr (fun _ hv => prox_forward_lower ht hf hv) hg he, ?_⟩
  intro x w s hx hw
  obtain ⟨v, rfl⟩ := (prox_linear_bijective hr).2 w
  rw [prox_line_second hg hx, prox_transport_hessian hf.smooth hg he]
  exact prox_forward_upper ht hf (fun hv => hw (by rw [hv, map_zero]))

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.prox_strict_equiv
#print axioms Kasumi.Impact.Envelope.prox_smooth_inverse
#print axioms Kasumi.Impact.Envelope.prox_transport
#print axioms Kasumi.Impact.Envelope.prox_transport_hessian
#print axioms Kasumi.Impact.Envelope.prox_transport_good
#print axioms Kasumi.Impact.Envelope.prox_transport_tight
