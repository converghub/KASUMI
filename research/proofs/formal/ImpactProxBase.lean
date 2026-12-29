import ImpactEnvelopeSlope
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The Riesz representative of a jet and the quadratic form of the Hessian. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {K : Set (Dual E)} {f : E → ℝ} {p : E} {t : ℝ}

def vector (L : Dual E) : E := (InnerProductSpace.toDual ℝ E).symm L

theorem norm_vector (L : Dual E) : ‖vector L‖ = ‖L‖ :=
  (InnerProductSpace.toDual ℝ E).symm.norm_map L

theorem vector_inner (L : Dual E) (v : E) : ⟪vector L, v⟫ = L v :=
  InnerProductSpace.toDual_symm_apply

theorem inner_vector (L : Dual E) (v : E) : ⟪v, vector L⟫ = L v := by
  rw [real_inner_comm, vector_inner]

theorem vector_sub (L M : Dual E) : vector (L - M) = vector L - vector M :=
  map_sub (InnerProductSpace.toDual ℝ E).symm L M

theorem vector_self (L : Dual E) : L (vector L) = ‖L‖ ^ 2 := by
  rw [← vector_inner, real_inner_self_eq_norm_sq, norm_vector]

def TightAt (t : ℝ) (K : Set (Dual E)) (f : E → ℝ) (p : E) :=
  GoodAt K f p ∧ ∀ (x v : E) (s : ℝ), line x v s = p → v ≠ 0 →
    t * deriv (deriv (fun a => f (line x v a))) s < ‖v‖ ^ 2

def proxGrad (f : E → ℝ) (p : E) : E := vector (fderiv ℝ f p)
def proxH (f : E → ℝ) (p : E) : E →L[ℝ] E := fderiv ℝ (proxGrad f) p

theorem prox_smooth_grad (h : ContDiffAt ℝ (⊤ : ℕ∞) f p) :
    ContDiffAt ℝ (⊤ : ℕ∞) (proxGrad f) p :=
  (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp p
    (h.fderiv_right (by norm_num))

theorem prox_hessian_apply (h : ContDiffAt ℝ (⊤ : ℕ∞) f p) (v w : E) :
    ⟪proxH f p v, w⟫ = fderiv ℝ (fderiv ℝ f) p v w := by
  have hd : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ f) p := h.fderiv_right (by norm_num)
  have h' := (InnerProductSpace.toDual ℝ E).symm.hasFDerivAt.comp p
    (hd.differentiableAt (by norm_num)).hasFDerivAt
  unfold proxH
  rw [show fderiv ℝ (proxGrad f) p = _ from h'.fderiv]
  exact vector_inner _ _

theorem prox_symmetric (h : ContDiffAt ℝ (⊤ : ℕ∞) f p) (v w : E) :
    ⟪proxH f p v, w⟫ = ⟪proxH f p w, v⟫ := by
  rw [prox_hessian_apply h, prox_hessian_apply h]
  exact h.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)) v w

theorem prox_line_second (h : ContDiffAt ℝ (⊤ : ℕ∞) f p)
    {x v : E} {s : ℝ} (he : line x v s = p) :
    deriv (deriv (fun a => f (line x v a))) s = ⟪proxH f p v, v⟫ := by
  subst p
  have hc := (h.of_le (show (1 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) by norm_num)).eventually
    (by norm_num)
  have hline : deriv (fun a => f (line x v a)) =ᶠ[𝓝 s]
      (fun a => fderiv ℝ f (line x v a) v) := by
    filter_upwards [(line_cont x v).continuousAt.eventually hc] with a ha
    exact ((ha.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt a (line_deriv _ _ a)).deriv
  have hd : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ f) (line x v s) :=
    h.fderiv_right (by norm_num)
  have h' := (hd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
    (line_deriv x v s)
  rw [hline.deriv_eq, prox_hessian_apply h]
  simpa only [map_zero, add_zero, Function.comp_apply] using
    (h'.clm_apply (hasDerivAt_const s v)).deriv

theorem prox_pos (h : GoodAt K f p) {v : E} (hv : v ≠ 0) :
    0 < ⟪proxH f p v, v⟫ := by
  rw [← prox_line_second h.smooth (line_zero p v)]
  exact h.positive _ _ _ (line_zero _ _) hv

theorem prox_upper (h : TightAt t K f p) {v : E} (hv : v ≠ 0) :
    t * ⟪proxH f p v, v⟫ < ‖v‖ ^ 2 := by
  rw [← prox_line_second h.1.smooth (line_zero p v)]
  exact h.2 _ _ _ (line_zero _ _) hv

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.norm_vector
#print axioms Kasumi.Impact.Envelope.vector_inner
#print axioms Kasumi.Impact.Envelope.inner_vector
#print axioms Kasumi.Impact.Envelope.vector_sub
#print axioms Kasumi.Impact.Envelope.vector_self
#print axioms Kasumi.Impact.Envelope.prox_smooth_grad
#print axioms Kasumi.Impact.Envelope.prox_hessian_apply
#print axioms Kasumi.Impact.Envelope.prox_symmetric
#print axioms Kasumi.Impact.Envelope.prox_line_second
#print axioms Kasumi.Impact.Envelope.prox_pos
#print axioms Kasumi.Impact.Envelope.prox_upper
