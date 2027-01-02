import medium_range

/-! Exact range certificate for the ordinary mass on a real Hilbert space.
Visibility supplies injectivity, but no uniform lower mass bound is assumed. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled MeasureTheory
open scoped RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (L : Kernel H) (b : Body)

/-- Riesz representative of physical mass without the background Hilbert term. -/
def gram : H →L[ℝ] H :=
  (InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ordinary L b)

theorem gram_inner (v w : H) : ⟪gram L b v,w⟫ = ordinary L b v w :=
  InnerProductSpace.toDual_symm_apply

theorem gram_flip (v w : H) : ⟪v,gram L b w⟫ = ordinary L b v w := by
  rw [real_inner_comm, gram_inner, ordinary_swap]

theorem gram_self_zero (hv : Visible L b) (v : H) (he : ⟪gram L b v,v⟫ = 0) :
    v = 0 := by
  rw [gram_inner, ordinary_form, real_inner_self_eq_norm_sq] at he
  have hz : ∫ x, sq (displ L v x) ∂b.mass = 0 := by
    linarith only [mass_energy L b v, he]
  have hd : Continuous (displ L v) :=
    continuous_pi fun i => (L.smooth i).continuous.inner continuous_const
  have hs := Motion.sq_c1.continuous.comp hd
  rw [integral_eq_zero_iff_of_nonneg (fun _ => Motion.sq_pos _) (mass_integrable b hs)] at hz
  exact hv v fun x hx => (Motion.sq_eq_zero _).mp
    (b.detect hs.continuousOn continuousOn_const hz hx)

theorem gram_inj (hv : Visible L b) : Function.Injective (gram L b) := by
  intro v w he
  apply sub_eq_zero.mp
  apply gram_self_zero L b hv
  rw [map_sub, he, sub_self, inner_zero_left]

theorem gram_dense (hv : Visible L b) : DenseRange (gram L b) := by
  let K := LinearMap.range (gram L b).toLinearMap
  have ht : K.topologicalClosure = ⊤ := by
    apply Submodule.orthogonal_eq_bot_iff.mp
    apply le_bot_iff.mp
    intro v hv'
    exact gram_self_zero L b hv v
      ((Submodule.mem_orthogonal _ v).mp hv' (gram L b v)
        (K.le_topologicalClosure ⟨v, rfl⟩))
  intro x
  change x ∈ K.topologicalClosure
  rw [ht]
  exact Submodule.mem_top

/-- A force has a physical acceleration of norm at most `C` precisely when its
action on every test velocity is bounded by `C` times the mass image norm.
The functional is first defined on the actual range, which need not be closed. -/
theorem dominated_load (hv : Visible L b) (z : H) {C : ℝ} (hc : 0 ≤ C) :
    (∀ w : H, |⟪z,w⟫| ≤ C * ‖gram L b w‖) ↔ ∃ a : H, gram L b a = z ∧ ‖a‖ ≤ C := by
  constructor
  · intro hz
    let K := LinearMap.range (gram L b).toLinearMap
    let e : H ≃ₗ[ℝ] K := LinearEquiv.ofInjective (gram L b).toLinearMap (gram_inj L b hv)
    let f : K →ₗ[ℝ] ℝ := (innerₗ H z).comp e.symm.toLinearMap
    have hf (w : H) : f (e w) = ⟪z,w⟫ := by
      change ⟪z,e.symm (e w)⟫ = _
      rw [e.symm_apply_apply]
    have hb (u : K) : ‖f u‖ ≤ C * ‖u‖ := by
      obtain ⟨w,rfl⟩ := e.surjective u
      rw [hf, Real.norm_eq_abs]
      exact hz w
    let F := f.mkContinuous C hb
    obtain ⟨g,hg,hn⟩ := Real.exists_extension_norm_eq K F
    refine ⟨(InnerProductSpace.toDual ℝ H).symm g, ?_, ?_⟩
    · apply ext_inner_right ℝ
      intro w
      rw [gram_inner, ← gram_flip, InnerProductSpace.toDual_symm_apply]
      exact (hg (e w)).trans (hf w)
    · rw [LinearIsometryEquiv.norm_map, hn]
      exact F.opNorm_le_bound hc hb
  · rintro ⟨a,rfl,ha⟩ w
    rw [gram_inner, ← gram_flip]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.gram_inner
#print axioms Kasumi.FreeBoundary.Medium.gram_flip
#print axioms Kasumi.FreeBoundary.Medium.gram_self_zero
#print axioms Kasumi.FreeBoundary.Medium.gram_inj
#print axioms Kasumi.FreeBoundary.Medium.gram_dense
#print axioms Kasumi.FreeBoundary.Medium.dominated_load
