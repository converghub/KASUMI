import ImpactHessianJets

/-! The cubic is strictly convex on its open region. Its gradient there is
124/125-Lipschitz, as follows from the exact midpoint Hessian formula. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Set
open scoped NNReal

theorem hessian_patch_strict : StrictConvexOn ℝ hessianPatch hessianExample := by
  refine ⟨hessian_patch_convex, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  let m := a • x + b • y
  have hm : m ∈ hessianPatch := hessian_patch_convex hx hy ha.le hb.le hab
  have hd : a • (x - m) + b • (y - m) = 0 := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    exact sub_self m
  have he : a * tangent hessianExample m x + b * tangent hessianExample m y =
      hessianExample m := by
    have h := congrArg (fderiv ℝ hessianExample m) hd
    rw [map_add, map_smul, map_smul, map_zero, smul_eq_mul, smul_eq_mul] at h
    unfold tangent
    linarith only [h, congrArg (· * hessianExample m) hab]
  have hs := fun z (hz : z ∈ hessianPatch) (hn : m ≠ z) =>
    strict_support hessian_patch_convex (fun _ h => (hessian_tight h).1) hm hz hn
  change hessianExample m < a * hessianExample x + b * hessianExample y
  rw [← he]
  rcases eq_or_ne m x with h | h
  · have hx' : tangent hessianExample m x = hessianExample x := by rw [h]; simp [tangent]
    rw [hx']
    exact add_lt_add_left (mul_lt_mul_of_pos_left (hs y hy (h ▸ hxy)) hb) _
  have hy' : tangent hessianExample m y ≤ hessianExample y := by
    rcases eq_or_ne m y with e | e
    · rw [e]; simp [tangent]
    exact (hs y hy e).le
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hs x hx h) ha)
    (mul_le_mul_of_nonneg_left hy' hb.le)

theorem hessian_midpoint_identity (x y : Plane) :
    let m := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
    let a := m 0 / 3
    let b := 9 / 20 - m 1 / 3
    ‖fderiv ℝ hessianExample x - fderiv ℝ hessianExample y‖ ^ 2 =
      hessianForm a b ((x - y) 0) ((x - y) 1) - (a * (1 - a) - b ^ 2) * ‖x - y‖ ^ 2 := by
  rw [hessian_dual_norm, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]
  simp only [ContinuousLinearMap.sub_apply, hessian_gradient, hessianDx, hessianDs,
    hessianForm, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, fst, snd]
  ring

theorem hessian_patch_lipschitz :
    LipschitzOnWith (124 / 125) (fderiv ℝ hessianExample) hessianPatch := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro x hx y hy
  rcases eq_or_ne x y with h | h
  · rw [h]; simp
  let m := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hm : m ∈ hessianPatch :=
    hessian_patch_convex hx hy (by norm_num) (by norm_num) (by norm_num)
  have hv := sub_ne_zero.mpr h
  have hd := hessian_margin hm
  have hu := (hessian_form_bounds (by linarith only [hm.1.1])
    (by linarith only [hm.1.2]) hd hv).2
  rw [NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_ofNat]
  apply le_of_sq_le_sq _ (by positivity)
  rw [hessian_midpoint_identity]
  linarith only [hu, mul_lt_mul_of_pos_right hd (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))]

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.hessian_patch_strict
#print axioms Kasumi.Impact.Envelope.hessian_midpoint_identity
#print axioms Kasumi.Impact.Envelope.hessian_patch_lipschitz
