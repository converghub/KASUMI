import ImpactHessianJets

/-! Quantitative obstruction on the physical half-plane. The lower edge of
the box forces a curvature of at least 265/256 somewhere on an explicit
segment. The corresponding gradient bound needs only differentiability. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Set
open scoped Topology NNReal

def hessianStart := pair 2 (-1 / 40)
def hessianProbe := pair (-128 / 265) (-352 / 795)

theorem hessian_probe_ne : hessianProbe ≠ 0 := by
  intro h
  have he := congrArg (fun p : Plane => p 0) h
  norm_num [hessianProbe, fst] at he

theorem hessian_probe_domain {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    line hessianStart hessianProbe s ∈ positive := by
  simp only [positive, mem_setOf, line, hessianStart, hessianProbe, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, fst]
  linarith only [hs.2]

theorem hessian_probe_outside {s : ℝ} (hs : 0 < s) :
    line hessianStart hessianProbe s ∉ hessianBox := by
  intro h
  have hh := h.2.1
  simp only [line, hessianStart, hessianProbe, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, snd] at hh
  linarith only [hh, hs]

variable {f : Plane → ℝ}

theorem hessian_probe_lower (hf : DifferentiableOn ℝ f positive) (hc : ConvexOn ℝ positive f)
    (he : EqOn f hessianExample hessianBox) :
    265 / 256 * ‖hessianProbe‖ ^ 2 ≤
      2 * (f (hessianStart + hessianProbe) - tangent f hessianStart (hessianStart + hessianProbe)) := by
  let x := pair 1 (-1 / 40)
  have hx : x ∈ hessianBox := by norm_num [x, hessianBox, fst, snd]
  have hy : hessianStart ∈ hessianBox := by norm_num [hessianStart, hessianBox, fst, snd]
  have hx' := hessian_patch_positive (hessian_box_subset hx)
  have hy' := hessian_patch_positive (hessian_box_subset hy)
  have hz : hessianStart + hessianProbe ∈ positive := by
    simpa only [line, one_smul] using hessian_probe_domain (right_mem_Icc.mpr zero_le_one)
  have hdx := hf.differentiableAt (positive_open.mem_nhds hx')
  have hdy := hf.differentiableAt (positive_open.mem_nhds hy')
  have hs := hessian_convex_support hdx hc hx' hz
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_right hs _) (by norm_num))
  rw [tangent, tangent, he hx, he hy, hessian_box_deriv hdx he hx, hessian_box_deriv hdy he hy,
    PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  simp only [hessian_gradient, hessianDx, hessianDs, hessianExample, x, hessianStart,
    hessianProbe, PiLp.sub_apply, PiLp.add_apply, fst, snd]
  norm_num

theorem hessian_probe_derivative (hf : DifferentiableOn ℝ f positive)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun a => f (line hessianStart hessianProbe a))
      (fderiv ℝ f (line hessianStart hessianProbe s) hessianProbe) s :=
  (hf.differentiableAt (positive_open.mem_nhds (hessian_probe_domain hs))).hasFDerivAt.comp_hasDerivAt
    s (line_deriv _ _ _)

theorem hessian_gradient_loss (hf : DifferentiableOn ℝ f positive) (hc : ConvexOn ℝ positive f)
    (he : EqOn f hessianExample hessianBox) {L : ℝ≥0}
    (hl : LipschitzOnWith L (fderiv ℝ f) positive) :
    (265 : ℝ) / 256 ≤ L := by
  obtain ⟨s, hs, h⟩ := hessian_first_remainder
    (fun _ ht => (hessian_probe_derivative hf ht).differentiableAt)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1 := Ioo_subset_Icc_self hs
  rw [(hessian_probe_derivative hf h1).deriv, (hessian_probe_derivative hf h0).deriv,
    line_zero, show line hessianStart hessianProbe 1 = hessianStart + hessianProbe by simp [line]] at h
  have hLip := hl.norm_sub_le (hessian_probe_domain h1) (hessian_probe_domain h0)
  rw [line_zero, show line hessianStart hessianProbe s - hessianStart = s • hessianProbe
      by simp [line], norm_smul, Real.norm_of_nonneg hs.1.le] at hLip
  have hb := (fderiv ℝ f (line hessianStart hessianProbe s) -
    fderiv ℝ f hessianStart).le_of_opNorm_le hLip hessianProbe
  rw [ContinuousLinearMap.sub_apply, Real.norm_eq_abs, h] at hb
  have ha := hessian_probe_lower hf hc he
  rw [tangent, add_sub_cancel_left] at ha
  apply le_of_mul_le_mul_right _ (mul_pos hs.1 (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hessian_probe_ne)))
  linarith only [mul_le_mul_of_nonneg_left ha hs.1.le, (le_abs_self _).trans hb]

theorem hessian_curvature_loss (hf : ContDiffOn ℝ 2 f positive) (hc : ConvexOn ℝ positive f)
    (he : EqOn f hessianExample hessianBox) :
    ∃ s ∈ Ioo (0 : ℝ) 1, line hessianStart hessianProbe s ∈ positive \ hessianBox ∧
      265 / 256 * ‖hessianProbe‖ ^ 2 ≤
        deriv (deriv (fun a => f (line hessianStart hessianProbe a))) s := by
  let V := line hessianStart hessianProbe ⁻¹' positive
  have ho : IsOpen V := positive_open.preimage (line_cont _ _)
  have hl : ContDiff ℝ 2 (line hessianStart hessianProbe) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hu : ContDiffOn ℝ 2 (fun a => f (line hessianStart hessianProbe a)) V :=
    hf.comp hl.contDiffOn (fun _ ha => ha)
  have hd := hf.differentiableOn (by norm_num)
  have hdu := (hu.deriv_of_isOpen ho (m := 1) (by norm_num)).differentiableOn le_rfl
  obtain ⟨s, hs, h⟩ := hessian_remainder
    (fun _ ht => (hessian_probe_derivative hd ht).differentiableAt)
    (fun _ ht => hdu.differentiableAt (ho.mem_nhds (hessian_probe_domain ht)))
  refine ⟨s, hs, ⟨hessian_probe_domain (Ioo_subset_Icc_self hs), hessian_probe_outside hs.1⟩, ?_⟩
  rw [h, (hessian_probe_derivative hd (left_mem_Icc.mpr zero_le_one)).deriv,
    line_zero, show line hessianStart hessianProbe 1 = hessianStart + hessianProbe by simp [line]]
  have ha := hessian_probe_lower hd hc he
  rw [tangent, add_sub_cancel_left] at ha
  linarith only [ha]

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.hessian_probe_ne
#print axioms Kasumi.Impact.Envelope.hessian_probe_domain
#print axioms Kasumi.Impact.Envelope.hessian_probe_outside
#print axioms Kasumi.Impact.Envelope.hessian_probe_lower
#print axioms Kasumi.Impact.Envelope.hessian_probe_derivative
#print axioms Kasumi.Impact.Envelope.hessian_gradient_loss
#print axioms Kasumi.Impact.Envelope.hessian_curvature_loss
