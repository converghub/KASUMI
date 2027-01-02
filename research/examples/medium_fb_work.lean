import medium_fb_ledger
import medium_fb_integrals

/-! Work over a time interval, per radian and unit axial length.
The gas gains both compression work and heat from internal viscosity. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback
open Set

variable {n : ℕ} (S : Model n) {x : ℝ → Phase n} {u : Phase n} {T t : ℝ}

theorem compression_continuous (hx : Path (flow S) (admissible n) u T x) :
    ContinuousOn (fun r => compression (x r)) (Icc 0 T) := by
  have cx : ContinuousOn x (Icc 0 T) := fun r hr =>
    (hx.2 r hr).2.continuousAt.continuousWithinAt
  unfold compression therm
  refine ContinuousOn.neg (continuousOn_finset_sum _ fun i _ => ?_)
  have cd : ContinuousOn (fun r => D (x r) i) (Icc 0 T) :=
    (smooth_jump (f := H) (fun j => (contDiff_apply ℝ ℝ j).comp contDiff_snd.snd.fst)
      i).continuous.comp_continuousOn cx
  exact (((smooth_k i).continuous.comp_continuousOn cx).div
    (((smooth_v i).continuous.comp_continuousOn cx).pow 2)
    (fun r hr => pow_ne_zero 2 ((hx.2 r hr).1 i).1.ne')).mul cd

theorem input_continuous (hx : Path (flow S) (admissible n) u T x) (β s : ℝ) :
    ContinuousOn (fun r => input S β s r (x r)) (Icc 0 T) := by
  have ch : ContinuousOn (fun r => h (x r)) (Icc 0 T) :=
    fun r hr => (H_rate S (hx.2 r hr).2 _).continuousAt.continuousWithinAt
  have cv : ContinuousOn (sleeveSpeed S.d β s) (Icc 0 T) :=
    fun r _ => (sleeve_accel S.d β s r).continuousAt.continuousWithinAt
  exact (S.regular.continuous.continuousOn.neg.mul ch).add
    (continuousOn_const.mul (cv.add continuousOn_const))

theorem gas_identity (hx : Path (flow S) (admissible n) u T x) (ht : t ∈ Icc 0 T) :
    (∫ r in (0:ℝ)..t, compression (x r)) =
      inside (x t) - inside u - warmed S x T t := by
  have sub : uIcc 0 t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  have hd (r) (hr : r ∈ uIcc 0 t) :
      HasDerivAt (fun v => inside (x v) - warmed S x T v) (compression (x r)) r := by
    obtain ⟨hz,hv⟩ := hx.2 r (sub hr)
    exact ((gas_ledger S hz hv).sub (warmed_rate S hx (sub hr))).congr_deriv
      (add_sub_cancel_right _ _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((compression_continuous S hx).mono sub).intervalIntegrable,hx.1,warmed_zero]
  ring

/-- The heat transferred to the gas is included in the internal energy change. -/
theorem total_work_identity (hu : u.1 = 0) (hx : Path (flow S) (admissible n) u T x)
    {β : ℝ} (hb : 0 ≤ β) (s : ℝ) (ht : t ∈ Icc 0 T) :
    mechanical S β s t (x t) - mechanical S β s 0 u + (inside (x t) - inside u) +
      (spent S x T t + β*s^2*t) = ∫ r in (0:ℝ)..t, input S β s r (x r) := by
  have sub : uIcc 0 t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  have hd (r) (hr : r ∈ uIcc 0 t) :
      HasDerivAt (fun v => mechanical S β s v (x v) + inside (x v) +
        spent S x T v + β*s^2*v) (input S β s r (x r)) r := by
    have hc := match_power S hu hx hb s (sub hr)
    refine (((hc.power.add hc.gas).add (spent_rate S hx (sub hr))).add
      ((hasDerivAt_id' r).const_mul (β*s^2))).congr_deriv ?_
    rw [five_sum]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((input_continuous S hx β s).mono sub).intervalIntegrable,hx.1,spent_zero]
  ring

/-- The change in mechanical energy plus compression work and all five
dissipative contributions equals the work supplied by the actuators. -/
theorem work_identity (hu : u.1 = 0) (hx : Path (flow S) (admissible n) u T x)
    {β : ℝ} (hb : 0 ≤ β) (s : ℝ) (ht : t ∈ Icc 0 T) :
    mechanical S β s t (x t) - mechanical S β s 0 u +
      (∫ r in (0:ℝ)..t, compression (x r)) +
      (warmed S x T t + spent S x T t + β*s^2*t) =
      ∫ r in (0:ℝ)..t, input S β s r (x r) := by
  rw [gas_identity S hx ht,← total_work_identity S hu hx hb s ht]
  ring

end Kasumi.FreeBoundary.Medium.Annulus.Feedback
end

#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.compression_continuous
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.input_continuous
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.gas_identity
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.total_work_identity
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.work_identity
