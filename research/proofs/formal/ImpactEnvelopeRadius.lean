import ImpactEnvelopeLocal

/-! A rounded distance with first derivative bounded by one and
strictly positive curvature in every direction. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E]

def radius (p : E) (r : ℝ) (x : E) := √(r^2 + ‖x-p‖^2)

variable {r : ℝ} (p x v : E) (hr : 0 < r)

theorem radius_bounds :
    ‖x-p‖ ≤ radius p r x ∧ radius p r x ≤ |r| + ‖x-p‖ := by
  refine ⟨Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)),?_⟩
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  nlinarith [mul_nonneg (abs_nonneg r) (norm_nonneg (x-p)),sq_abs r]

theorem radius_center : radius p r p = |r| := by simp [radius,Real.sqrt_sq_eq_abs]

theorem radius_sq : radius p r x ^ 2 = r^2 + ‖x-p‖^2 :=
  Real.sq_sqrt (by positivity)

include hr

theorem radius_pos : 0 < radius p r x := by unfold radius; positivity

variable [InnerProductSpace ℝ E]

theorem radius_smooth : ContDiff ℝ (⊤ : ℕ∞) (radius p r) :=
  (contDiff_const.add ((contDiff_id.sub contDiff_const).norm_sq ℝ)).sqrt (fun _ => by positivity)

theorem radius_deriv (t : ℝ) :
    HasDerivAt (fun s => radius p r (line x v s))
      (⟪line x v t - p,v⟫ / radius p r (line x v t)) t := by
  have h := ((line_deriv x v t).sub_const p).norm_sq.const_add (r^2)
  apply (h.sqrt (by positivity)).congr_deriv
  unfold radius
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem radius_fderiv :
    fderiv ℝ (radius p r) x v = ⟪x-p,v⟫ / radius p r x := by
  have he := (variation ((radius_smooth p hr).differentiable (by norm_num) x) v).unique
    (radius_deriv p x v hr 0)
  rwa [line_zero] at he

theorem radius_norm : ‖fderiv ℝ (radius p r) x‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => ?_)
  rw [radius_fderiv p x y hr,Real.norm_eq_abs,abs_div,abs_of_pos (radius_pos p x hr),one_mul]
  apply (div_le_iff₀ (radius_pos p x hr)).mpr
  rw [mul_comm]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (radius_bounds _ _).1 (norm_nonneg _))

theorem radius_accel (t : ℝ) :
    HasDerivAt (deriv (fun s => radius p r (line x v s)))
      ((‖v‖^2 * radius p r (line x v t)^2 - ⟪line x v t-p,v⟫^2) /
        radius p r (line x v t)^3) t := by
  have e : deriv (fun s => radius p r (line x v s)) =
      fun s => ⟪line x v s - p,v⟫ / radius p r (line x v s) :=
    funext fun s => (radius_deriv p x v hr s).deriv
  rw [e]
  have hi := ((line_deriv x v t).sub_const p).inner ℝ (hasDerivAt_const t v)
  have hp := radius_pos p (line x v t) hr
  apply (hi.div (radius_deriv p x v hr t) hp.ne').congr_deriv
  simp only [inner_zero_right,add_zero,real_inner_self_eq_norm_sq]
  field_simp
  ring

theorem radius_strict (t : ℝ) (hv : v ≠ 0) :
    0 < deriv (deriv (fun s => radius p r (line x v s))) t := by
  rw [(radius_accel p x v hr t).deriv]
  apply div_pos _ (pow_pos (radius_pos p _ hr) _)
  rw [radius_sq,mul_add]
  have hc := sq_le_sq.mpr ((abs_real_inner_le_norm (line x v t - p) v).trans
    (le_abs_self _))
  rw [mul_pow,mul_comm (‖line x v t-p‖^2)] at hc
  exact sub_pos.mpr (lt_add_of_pos_of_le (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hv))
    (sq_pos_of_pos hr)) hc)

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.radius_bounds
#print axioms Kasumi.Impact.Envelope.radius_center
#print axioms Kasumi.Impact.Envelope.radius_sq
#print axioms Kasumi.Impact.Envelope.radius_pos
#print axioms Kasumi.Impact.Envelope.radius_smooth
#print axioms Kasumi.Impact.Envelope.radius_deriv
#print axioms Kasumi.Impact.Envelope.radius_fderiv
#print axioms Kasumi.Impact.Envelope.radius_norm
#print axioms Kasumi.Impact.Envelope.radius_accel
#print axioms Kasumi.Impact.Envelope.radius_strict
