import free_flight
import free_map
import EvolveSolidParcel

/-! Recovery on all measurable reference regions and volume transport.
The determinant identity extends to the first singular configuration
without dividing by the scale there. -/
noncomputable section
namespace Kasumi.FreeBoundary.Drift
open Coupled hiding elastic
open Set MeasureTheory

variable (d : Drift)

/-- The homogeneous determinant identity also holds at zero scale. -/
theorem scaled_jac (r t : ℝ) (x : Vec) :
    jac (r • eye + t • spatial d.U x) = r ^ 3 := by
  let f := fun a : ℝ => jac (a • eye + t • spatial d.U x)
  have hf : Continuous f := by
    unfold f jac
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    simp only [Matrix.of_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  have h : EqOn f (fun a => a^3) ({0}ᶜ : Set ℝ) := by
    intro a ha
    have hn : a ≠ 0 := ha
    change jac (a • eye + t • spatial d.U x) = a ^ 3
    rw [show a • eye + t • spatial d.U x = a • (eye + (t/a) • spatial d.U x) by
      rw [smul_add,smul_smul,mul_div_cancel₀ _ hn]]
    generalize he : eye + (t/a) • spatial d.U x = A
    have hu : jac A = 1 := he ▸ d.unit x (t/a)
    change Matrix.det (a • Matrix.of A) = _
    change Matrix.det (Matrix.of A) = 1 at hu
    rw [Matrix.det_smul,hu,mul_one]
    simp [Axis]
  exact h.closure hf (continuous_id.pow 3) (dense_compl_singleton 0 r)

theorem flight_differentiable (c t : ℝ) :
    Differentiable ℝ ((d.flight c).pos t) :=
  (differentiable_id.const_smul _).add ((d.smooth.differentiable le_rfl).const_smul _)

theorem gradient_recovery {m : Motion} {b : Body} {c t : ℝ}
    (hr : m.Regular b c t) (he : EqOn (m.pos t) ((d.flight c).pos t) b.region) :
    ∀ᵐ x ∂b.vol, m.F t x = dilation c t • eye + t • spatial d.U x ∧
      m.J t x = dilation c t ^ 3 := by
  filter_upwards [Motion.match_gradient hr he (d.flight_differentiable c t)] with x hg
  rw [Motion.J,hg,flight_F,d.scaled_jac]
  exact ⟨rfl,rfl⟩

theorem flight_volume {c t : ℝ} (hp : 0 < dilation c t) {S : Set Vec}
    (hs : MeasurableSet S) :
    volume ((d.flight c).pos t '' S) =
      ENNReal.ofReal (dilation c t ^ 3) * volume S := by
  have hF : ∀ x ∈ S, HasFDerivWithinAt ((d.flight c).pos t)
      (fderiv ℝ ((d.flight c).pos t) x) S x :=
    fun x _ => (d.flight_differentiable c t x).hasFDerivAt.hasFDerivWithinAt
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hs hF
    (d.flight_injective hp.ne').injOn,← setLIntegral_const]
  refine lintegral_congr fun x => ?_
  rw [Evolve.Solid.det_gradient]
  change ENNReal.ofReal |(d.flight c).J t x| = _
  rw [d.flight_J c t hp,abs_of_pos (pow_pos hp _)]

end Kasumi.FreeBoundary.Drift
end

#print axioms Kasumi.FreeBoundary.Drift.scaled_jac
#print axioms Kasumi.FreeBoundary.Drift.flight_differentiable
#print axioms Kasumi.FreeBoundary.Drift.gradient_recovery
#print axioms Kasumi.FreeBoundary.Drift.flight_volume
