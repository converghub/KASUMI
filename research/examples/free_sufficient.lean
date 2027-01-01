import free_launch

/-! The pointwise conditions on the initial velocity gradient suffice for
all physical space tests. The argument does not impose a global inverse
or spatial uniformity of the initial velocity. -/
noncomputable section
namespace Kasumi.FreeBoundary
open Coupled hiding elastic
open Set MeasureTheory

theorem coast_sufficient {v : Vec → Vec} {b : Body} {c T : ℝ}
    (hv : ContDiff ℝ 1 v) (hp : ∀ s ∈ Icc 0 T, 0 < dilation c s)
    (hj : ∀ t : ℝ, ∀ᵐ x ∂b.vol, jac (eye + t • spatial v x) = dilation c t ^ 3)
    (hs : ∀ᵐ x ∂b.shear, spatial v x = c • eye) : (coast v).Balance b c T 0 := by
  have hF (t : ℝ) : ∀ᵐ x ∂b.shear, (coast v).F t x = dilation c t • eye := by
    filter_upwards [hs] with x hx
    rw [coast_gradient hv,hx,smul_smul,dilation,add_smul,one_smul,mul_comm c t]
  have hE (t : ℝ) : (coast v).strain t =ᵐ[b.shear] (fun _ => 0) := by
    filter_upwards [hF t] with x hx
    rw [Motion.strain,hx,elastic_scale]
  have hC (t : ℝ) : (coast v).compression b t =ᵐ[b.vol]
      (fun _ => b.pressure / dilation c t ^ 3) := by
    filter_upwards [hj t] with x hx
    rw [Motion.compression,Motion.J,coast_gradient hv,hx]
  have hD (t : ℝ) : (coast v).ambient b c t =ᵐ[b.vol]
      (fun _ => b.pressure / dilation c t ^ 3) := by
    filter_upwards [hj t] with x hx
    rw [Motion.ambient,Motion.J,coast_gradient hv,hx,← radial_ambient b c t x]
    rw [Motion.ambient,radial_jac]
  have hload (t : ℝ) : (coast v).load b c t = b.base / dilation c t ^ 3 := by
    rw [Motion.load,integral_congr_ae (hD t),integral_div,Body.base]
  have htotal : (coast v).total b c =
      fun t => (coast v).kinetic b 0 + 2 * (b.base / dilation c t ^ 3) := by
    funext t
    have hk : (coast v).kinetic b t = (coast v).kinetic b 0 := rfl
    rw [Motion.total,hk,Motion.stored,integral_congr_ae (hE t),integral_zero,
      hload,Motion.internal,integral_congr_ae (hC t),integral_div,Body.base]
    ring
  refine ⟨?_,fun t _ _ hf => Drift.line_scalar b hv.continuous t hf,?_,?_⟩
  · intro t ht
    refine ⟨continuous_id.add (hv.continuous.const_smul _),hv.continuous,?_,?_,
      (integrable_const _).congr (hE t).symm,(integrable_const _).congr (hC t).symm,
      (integrable_const _).congr (hD t).symm⟩
    · intro x _
      simpa only [coast,one_smul] using (((hasDerivAt_id' t).smul_const (v x)).const_add x)
    · filter_upwards [hj t] with x hx
      rw [Motion.J,coast_gradient hv,hx]
      exact pow_pos (hp t ht) _
  · intro t _ f hf
    have hw : (coast v).tension f t =ᵐ[b.shear] (fun _ => 0) := by
      filter_upwards [hF t] with x hx
      rw [Motion.tension,hx,work_scale]
    have ha : (coast v).traction b c f t =ᵐ[b.vol] (fun _ => 0) := by
      filter_upwards [hC t,hD t] with x hx hy
      rw [Motion.traction,hx,hy,sub_self,zero_mul]
    refine ⟨(integrable_const _).congr hw.symm,(integrable_const _).congr ha.symm,?_⟩
    rw [integral_congr_ae hw,integral_congr_ae ha,integral_zero,integral_zero,sub_zero,add_zero]
    exact Drift.line_vector b hv.continuous t hf
  · intro t ht
    rw [htotal,hload,add_zero]
    refine ⟨_,?_,le_rfl⟩
    refine (((potential_rate (hp t ht) b.base).const_mul 2).const_add _).congr_deriv ?_
    ring

end Kasumi.FreeBoundary
end

#print axioms Kasumi.FreeBoundary.coast_sufficient
