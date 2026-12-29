import ImpactEnvelopeRadius

/-! A global, strictly convex replacement for a tangent. Its
gradient stays uniformly within a prescribed distance from the original
gradient. At distance R the replacement overtakes the local graph for R
sufficiently small. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {K : Set (Dual E)} {f g : E → ℝ} {p : E}

def cap (f : E → ℝ) (p : E) (a R : ℝ) (x : E) :=
  tangent f p x + a * (radius p (R/4) x - R/2)

theorem tangent_cont (f : E → ℝ) (p : E) : Continuous (tangent f p) :=
  continuous_const.add ((fderiv ℝ f p).continuous.comp (continuous_id.sub continuous_const))

variable {a R : ℝ}

theorem cap_center (f : E → ℝ) (p : E) (a : ℝ) (hR : 0 < R) :
    cap f p a R p = f p - a*R/4 := by
  rw [cap,tangent,radius_center,abs_of_pos (by positivity),sub_self,map_zero]
  ring

theorem cap_smooth (f : E → ℝ) (p : E) (a : ℝ) (hR : 0 < R) :
    ContDiff ℝ (⊤ : ℕ∞) (cap f p a R) :=
  (contDiff_const.add ((fderiv ℝ f p).contDiff.comp (contDiff_id.sub contDiff_const))).add
    (contDiff_const.mul ((radius_smooth p (by positivity : 0 < R/4)).sub contDiff_const))

theorem cap_gradient (f : E → ℝ) (p : E) (a : ℝ) (hR : 0 < R) (x : E) :
    fderiv ℝ (cap f p a R) x = fderiv ℝ f p + a • fderiv ℝ (radius p (R/4)) x := by
  have h₁ : HasFDerivAt (tangent f p) (fderiv ℝ f p) x := by
    exact (((fderiv ℝ f p).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p)).const_add (f p))
  have h₂ := ((radius_smooth p (by positivity : 0 < R/4)).differentiable
    (by norm_num) x).hasFDerivAt
  exact (h₁.add ((h₂.sub_const (R/2)).const_smul a)).fderiv

theorem cap_distance (f : E → ℝ) (p : E) (ha : 0 < a) (hR : 0 < R) (x : E) :
    dist (fderiv ℝ (cap f p a R) x) (fderiv ℝ f p) ≤ a := by
  rw [dist_eq_norm_sub,cap_gradient _ _ _ hR,add_sub_cancel_left]
  apply ContinuousLinearMap.opNorm_le_bound _ ha.le
  intro v
  rw [ContinuousLinearMap.smul_apply,smul_eq_mul,norm_mul,Real.norm_eq_abs,abs_of_pos ha]
  exact mul_le_mul_of_nonneg_left (by
    simpa only [one_mul] using (fderiv ℝ (radius p (R/4)) x).le_of_opNorm_le
      (radius_norm p x (by positivity)) v) ha.le

theorem cap_positive (f : E → ℝ) (p : E) (ha : 0 < a) (hR : 0 < R)
    (x v : E) (t : ℝ) (hv : v ≠ 0) :
    0 < deriv (deriv (fun s => cap f p a R (line x v s))) t := by
  have hp : 0 < R/4 := by positivity
  have h (s : ℝ) : HasDerivAt (fun u => tangent f p (line x v u)) (fderiv ℝ f p v) s :=
    (((fderiv ℝ f p).hasFDerivAt.comp_hasDerivAt s ((line_deriv x v s).sub_const p)).const_add _)
  let b := fun s => radius p (R/4) (line x v s)
  have he : deriv (fun s => cap f p a R (line x v s)) =
      fun s => fderiv ℝ f p v + a * deriv b s := by
    funext s
    have hb : HasDerivAt b (deriv b s) s := (radius_deriv p x v hp s).differentiableAt.hasDerivAt
    exact ((h s).add ((hb.sub_const (R/2)).const_mul a)).deriv
  have hh : 0 < deriv (deriv b) t := radius_strict p x v hp t hv
  have he' := (differentiableAt_of_deriv_ne_zero hh.ne').hasDerivAt
  rw [he,((he'.const_mul a).const_add (fderiv ℝ f p v)).deriv]
  exact mul_pos ha hh

theorem cap_good (ha : 0 < a) (hR : 0 < R)
    (hk : Metric.closedBall (fderiv ℝ f p) a ⊆ K) : Good K (cap f p a R) := by
  intro x
  exact ⟨(cap_smooth _ _ _ hR).contDiffAt,hk (cap_distance _ _ ha hR x),
    fun y v t _ hv => cap_positive f p ha hR y v t hv⟩

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.tangent_cont
#print axioms Kasumi.Impact.Envelope.cap_center
#print axioms Kasumi.Impact.Envelope.cap_smooth
#print axioms Kasumi.Impact.Envelope.cap_gradient
#print axioms Kasumi.Impact.Envelope.cap_distance
#print axioms Kasumi.Impact.Envelope.cap_positive
#print axioms Kasumi.Impact.Envelope.cap_good
