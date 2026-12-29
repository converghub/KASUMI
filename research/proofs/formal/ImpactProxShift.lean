import ImpactProxBase

/-! The signed gradient shift and its action on the positive quadratic form. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {K : Set (Dual E)} {f : E → ℝ} {p : E} {t : ℝ}

def proxShift (a : ℝ) (f : E → ℝ) (p : E) : E := p + a • proxGrad f p

def proxLinear (a : ℝ) (f : E → ℝ) (p : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + a • proxH f p

def proxLift (a : ℝ) (f : E → ℝ) (p : E) : ℝ := f p + a / 2 * ‖proxGrad f p‖ ^ 2

def ProxRegular (a : ℝ) (f : E → ℝ) (p : E) :=
  ∀ v : E, v ≠ 0 → 0 < ⟪proxLinear a f p v, v⟫

variable {a : ℝ}

theorem prox_linear_apply (a : ℝ) (f : E → ℝ) (p v : E) :
    proxLinear a f p v = v + a • proxH f p v := rfl

theorem prox_smooth_shift (h : ContDiffAt ℝ (⊤ : ℕ∞) f p) (a : ℝ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (proxShift a f) p :=
  contDiffAt_id.add ((prox_smooth_grad h).const_smul a)

theorem prox_smooth_lift (h : ContDiffAt ℝ (⊤ : ℕ∞) f p) (a : ℝ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (proxLift a f) p :=
  h.add (contDiffAt_const.mul ((prox_smooth_grad h).norm_sq ℝ))

theorem prox_deriv_shift (h : ContDiffAt ℝ (⊤ : ℕ∞) f p) (a : ℝ) :
    HasFDerivAt (proxShift a f) (proxLinear a f p) p :=
  (hasFDerivAt_id p).add
    (((prox_smooth_grad h).differentiableAt (by norm_num)).hasFDerivAt.const_smul a)

theorem prox_deriv_lift (h : ContDiffAt ℝ (⊤ : ℕ∞) f p) (a : ℝ) :
    HasFDerivAt (proxLift a f) ((fderiv ℝ f p).comp (proxLinear a f p)) p := by
  have hd := ((prox_smooth_grad h).differentiableAt (by norm_num)).hasFDerivAt
  have hf := (h.differentiableAt (by norm_num)).hasFDerivAt
  convert hf.add (hd.norm_sq.const_mul (a / 2)) using 1
  ext v
  change fderiv ℝ f p (v + a • proxH f p v) =
    fderiv ℝ f p v + a / 2 * (2 • ⟪proxGrad f p, proxH f p v⟫)
  rw [map_add, map_smul, smul_eq_mul, two_smul, proxGrad, vector_inner]
  ring

theorem prox_linear_bijective (h : ProxRegular a f p) :
    Function.Bijective (proxLinear a f p) := by
  have hk : LinearMap.ker (proxLinear a f p).toLinearMap = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr ?_
    intro v hv
    by_contra hn
    have hp := h v hn
    change proxLinear a f p v = 0 at hv
    simp [hv] at hp
  exact ⟨LinearMap.ker_eq_bot.mp hk,
    LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hk)⟩

theorem prox_forward_regular (ht : 0 < t) (h : GoodAt K f p) :
    ProxRegular t f p := by
  intro v hv
  rw [prox_linear_apply, inner_add_left, real_inner_self_eq_norm_sq, real_inner_smul_left]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos ht (prox_pos h hv))

theorem prox_backward_regular (h : TightAt t K f p) :
    ProxRegular (-t) f p := by
  intro v hv
  rw [prox_linear_apply, inner_add_left, real_inner_self_eq_norm_sq, real_inner_smul_left]
  linarith only [prox_upper h hv]

theorem prox_forward_lower (ht : 0 < t) (h : GoodAt K f p) {v : E} (hv : v ≠ 0) :
    0 < ⟪proxH f p v, proxLinear t f p v⟫ := by
  rw [prox_linear_apply, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  exact add_pos_of_pos_of_nonneg (prox_pos h hv) (mul_nonneg ht.le (sq_nonneg _))

theorem prox_forward_upper (ht : 0 < t) (h : GoodAt K f p) {v : E} (hv : v ≠ 0) :
    t * ⟪proxH f p v, proxLinear t f p v⟫ < ‖proxLinear t f p v‖ ^ 2 := by
  have hp := prox_forward_regular ht h v hv
  rw [← real_inner_self_eq_norm_sq, prox_linear_apply t f p v, inner_add_left,
    real_inner_smul_left]
  rw [prox_linear_apply, real_inner_comm] at hp
  exact lt_add_of_pos_left _ hp

theorem prox_backward_lower (ht : 0 < t) (h : TightAt t K f p) {v : E} (hv : v ≠ 0) :
    0 < ⟪proxH f p v, proxLinear (-t) f p v⟫ := by
  have hw : proxLinear (-t) f p v ≠ 0 := by
    intro e
    have hp := prox_backward_regular h v hv
    simp [e] at hp
  have hu : proxH f p v ≠ 0 := by
    intro e
    have hp := prox_pos h.1 hv
    simp [e] at hp
  have hp := prox_pos h.1 hw
  have hb := mul_lt_mul_of_pos_left (prox_upper h hu) ht
  rw [prox_linear_apply, neg_smul, ← sub_eq_add_neg, map_sub, map_smul,
    inner_sub_left, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
    inner_sub_right, real_inner_smul_right, prox_symmetric h.1.smooth (proxH f p v) v,
    real_inner_self_eq_norm_sq] at hp
  rw [prox_linear_apply, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  linarith only [hp, hb]

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.prox_linear_apply
#print axioms Kasumi.Impact.Envelope.prox_smooth_shift
#print axioms Kasumi.Impact.Envelope.prox_smooth_lift
#print axioms Kasumi.Impact.Envelope.prox_deriv_shift
#print axioms Kasumi.Impact.Envelope.prox_deriv_lift
#print axioms Kasumi.Impact.Envelope.prox_linear_bijective
#print axioms Kasumi.Impact.Envelope.prox_forward_regular
#print axioms Kasumi.Impact.Envelope.prox_backward_regular
#print axioms Kasumi.Impact.Envelope.prox_forward_lower
#print axioms Kasumi.Impact.Envelope.prox_forward_upper
#print axioms Kasumi.Impact.Envelope.prox_backward_lower
