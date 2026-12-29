import ImpactEnvelopeTight

/-! Compactly supported caloric perturbations. The first and second variations use real Fréchet derivatives. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Observation
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set (Dual E)} {D S : Set E} {f g : E → ℝ} {p q : E} {t : ℝ}

def vary (f g : E → ℝ) (a : ℝ) (p : E) := f p + a*g p
def d2 (f : E → ℝ) (p v : E) := fderiv ℝ (fderiv ℝ f) p v v

theorem smooth_D (hf : ContDiffAt ℝ (⊤ : ℕ∞) f p) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ f) p := hf.fderiv_right (by norm_num)

theorem grad (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (a : ℝ) :
    fderiv ℝ (vary f g a) p = fderiv ℝ f p + a • fderiv ℝ g p :=
  (hf.hasFDerivAt.add (hg.hasFDerivAt.const_smul a)).fderiv

theorem adjacent (hf : ContDiffAt ℝ (⊤ : ℕ∞) f p) :
    ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ f y := by
  have h := hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞))
  exact (h.eventually (by norm_num)).mono fun _ hy => hy.differentiableAt le_rfl

theorem hess (hf : ContDiffAt ℝ (⊤ : ℕ∞) f p) (hg : ContDiffAt ℝ (⊤ : ℕ∞) g p)
    (a : ℝ) (v : E) : d2 (vary f g a) p v = d2 f p v + a*d2 g p v := by
  have he : fderiv ℝ (vary f g a) =ᶠ[𝓝 p]
      (fun y => fderiv ℝ f y + a • fderiv ℝ g y) := by
    filter_upwards [adjacent hf,adjacent hg] with y hy hz
    exact grad hy hz a
  have h := ((smooth_D hf).differentiableAt (by norm_num)).hasFDerivAt.add
    (((smooth_D hg).differentiableAt (by norm_num)).hasFDerivAt.const_smul a)
  simp only [d2,he.fderiv_eq,h.fderiv,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]

theorem smooth_var (hf : ContDiffAt ℝ (⊤ : ℕ∞) f p) (hg : ContDiffAt ℝ (⊤ : ℕ∞) g p)
    (a : ℝ) : ContDiffAt ℝ (⊤ : ℕ∞) (vary f g a) p :=
  hf.add (contDiffAt_const.mul hg)

theorem d2_scale (p v : E) (f : E → ℝ) (c : ℝ) :
    d2 f p (c • v) = c^2 * d2 f p v := by
  simp only [d2,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

end Kasumi.Impact.Envelope.Observation
#print axioms Kasumi.Impact.Envelope.Observation.smooth_D
#print axioms Kasumi.Impact.Envelope.Observation.grad
#print axioms Kasumi.Impact.Envelope.Observation.adjacent
#print axioms Kasumi.Impact.Envelope.Observation.hess
#print axioms Kasumi.Impact.Envelope.Observation.smooth_var
#print axioms Kasumi.Impact.Envelope.Observation.d2_scale
