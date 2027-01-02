import medium_source
import medium_control

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem ordinary_rate (L : Kernel H) (b : Body) :
    KineticRate (fun v w => ordinary L b v w) := by
  intro v a t h
  have hd := (((ordinary L b).hasFDerivAt.comp_hasDerivAt t h).clm_apply h).div_const 2
  simpa only [Function.comp_apply,ordinary_swap L b (v t) a,add_self_div_two] using hd

theorem ordinary_positive (L : Kernel H) (b : Body) (v : H) : 0 ≤ ordinary L b v v := by
  rw [ordinary_form,real_inner_self_eq_norm_sq]
  exact sub_nonneg.mpr (mass_lower L b _)

variable [CompleteSpace H]

/-- Energy controls the observed velocity even without a mass floor. -/
theorem gram_speed (L : Kernel H) (b : Body) (v : H) :
    2 * ‖gram L b v‖ ≤ ordinary L b v v + ‖gram L b‖ := by
  let G := gram L b
  by_cases he : G v = 0
  · change 2 * ‖G v‖ ≤ _
    rw [he,norm_zero,mul_zero]
    exact add_nonneg (ordinary_positive L b v) (norm_nonneg _)
  let w := ‖G v‖⁻¹ • G v
  have hw : ‖w‖ = 1 := norm_smul_inv_norm he
  have hb : ordinary L b w w ≤ ‖G‖ := by
    rw [← gram_inner]
    exact (real_inner_le_norm _ _).trans (by rw [hw,mul_one]; simpa only [hw,mul_one] using G.le_opNorm w)
  have heq : ordinary L b v w = ‖G v‖ := by
    rw [← gram_inner]
    change ⟪G v,‖G v‖⁻¹ • G v⟫ = _
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,pow_two,
      inv_mul_cancel_left₀ (norm_pos_iff.mpr he).ne']
  have h := ordinary_positive L b (v-w)
  simp only [map_sub,ContinuousLinearMap.sub_apply,ordinary_swap L b w v] at h
  change 2 * ‖G v‖ ≤ ordinary L b v v + ‖G‖
  linarith only [hb,h,heq]

def physicalEnergy (S : System H) := testEnergy S (fun v w => ordinary S.L S.b v w)

def allowance (S : System H) (q v : H) (T : ℝ) :=
  physicalEnergy S (start q v) + T * S.inlet.cap

variable {S : System H} {q v : H} {T b t : ℝ} {x : ℝ → State H}

theorem ordinary_ledger (hx : OrdinaryMotion S q v T x) (ht : t ∈ Icc 0 T) :
    Sweep.Balanced (physicalEnergy S (start q v)) (physicalEnergy S (x t)) (account (x t).2.2 0) ∧
      Sweep.Nonnegative (account (x t).2.2 0) :=
  test_ledger (ordinary_rate S.L S.b) hx ht

theorem ordinary_control (hx : OrdinaryMotion S q v b x) (ht : t ∈ Icc 0 b) (hT : b ≤ T) :
    ‖gram S.L S.b (x t).2.1‖ ≤ allowance S q v T + ‖gram S.L S.b‖ / 2 ∧
      heat (x t).2.2 ≤ allowance S q v T := by
  obtain ⟨hl,hs,hr⟩ := losses hx ht
  have hh : 0 ≤ heat (x t).2.2 := add_nonneg (Finset.sum_nonneg (fun i _ => hl i)) hs
  have hp := stored_nonneg S.L S.b (hx.2 t ht).1
  have hw := (work_ceiling hx ht).trans (mul_le_mul_of_nonneg_right
    (ht.2.trans hT) S.inlet.cap_nonneg)
  have h := test_conserved (ordinary_rate S.L S.b) hx ht
  unfold testInvariant testEnergy at h
  unfold allowance physicalEnergy testEnergy
  constructor
  · linarith only [hp,hh,hr,hw,h,gram_speed S.L S.b (x t).2.1]
  · linarith only [hp,hr,hw,h,ordinary_positive S.L S.b (x t).2.1]

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.ordinary_rate
#print axioms Kasumi.FreeBoundary.Medium.ordinary_positive
#print axioms Kasumi.FreeBoundary.Medium.gram_speed
#print axioms Kasumi.FreeBoundary.Medium.ordinary_ledger
#print axioms Kasumi.FreeBoundary.Medium.ordinary_control
