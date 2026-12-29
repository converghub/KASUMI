import ImpactProx

/-! Necessity of the gradient gap. Twice applying Rolle's theorem gives an
exact directional remainder without continuity of the second derivative. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Set
open scoped RealInnerProductSpace

theorem hessian_first_remainder {u : ℝ → ℝ}
    (hu : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ u s) :
    ∃ s ∈ Ioo (0 : ℝ) 1, deriv u s - deriv u 0 = 2 * s * (u 1 - u 0 - deriv u 0) := by
  let c := u 1 - u 0 - deriv u 0
  let g := fun s : ℝ => u s - s * deriv u 0 - s ^ 2 * c
  let d := fun s : ℝ => deriv u s - deriv u 0 - 2 * s * c
  have hg (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt g (d s) s := by
    simpa [g, d] using (((hu s hs).hasDerivAt.sub ((hasDerivAt_id' s).mul_const (deriv u 0))).sub
      (((hasDerivAt_id' s).pow 2).mul_const c))
  obtain ⟨a, ha, hda⟩ := exists_hasDerivAt_eq_zero (f := g) (f' := d) zero_lt_one
    (fun s hs => (hg s hs).continuousAt.continuousWithinAt)
    (by unfold g c; ring) (fun s hs => hg s (Ioo_subset_Icc_self hs))
  exact ⟨a, ha, sub_eq_zero.mp hda⟩

theorem hessian_remainder {u : ℝ → ℝ} (hu : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ u s)
    (hu' : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (deriv u) s) :
    ∃ s ∈ Ioo (0 : ℝ) 1, deriv (deriv u) s = 2 * (u 1 - u 0 - deriv u 0) := by
  obtain ⟨a, ha, hda⟩ := hessian_first_remainder hu
  have hd := fun s (hs : s ∈ Icc (0 : ℝ) a) => hu' s ⟨hs.1, hs.2.trans ha.2.le⟩
  obtain ⟨s, hs, he⟩ := exists_deriv_eq_slope (deriv u) ha.1
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hd z (Ioo_subset_Icc_self hz)).differentiableWithinAt)
  refine ⟨s, ⟨hs.1, hs.2.trans ha.2⟩, ?_⟩
  rw [he, hda, sub_zero, div_eq_iff ha.1.ne']
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {t : ℝ} {x y v : E}

theorem hessian_line_remainder (hf : Differentiable ℝ f)
    (hd : Differentiable ℝ (deriv (fun s => f (line x v s)))) :
    ∃ s ∈ Ioo (0 : ℝ) 1, deriv (deriv (fun a => f (line x v a))) s =
      2 * (f (x + v) - tangent f x (x + v)) := by
  have hu : Differentiable ℝ (fun s => f (line x v s)) :=
    fun s => (hf _).comp s (line_deriv x v s).differentiableAt
  obtain ⟨s, hs, he⟩ := hessian_remainder (fun a _ => hu a) (fun a _ => hd a)
  refine ⟨s, hs, ?_⟩
  rw [he, (variation (hf x) v).deriv, tangent, line_zero,
    show line x v 1 = x + v by simp [line], add_sub_cancel_left]
  ring

theorem hessian_line_diff (hf : ContDiff ℝ 2 f) (x v : E) :
    Differentiable ℝ (deriv (fun s => f (line x v s))) := by
  have h : ContDiff ℝ (1 + 1) (fun s => f (line x v s)) :=
    hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  exact (contDiff_succ_iff_deriv.mp h).2.2.differentiable le_rfl

theorem hessian_convex_support {D : Set E} (hf : DifferentiableAt ℝ f x) (hc : ConvexOn ℝ D f)
    (hx : x ∈ D) (hy : y ∈ D) : tangent f x y ≤ f y := by
  have h : ConvexOn ℝ (line x (y - x) ⁻¹' D) (fun s => f (line x (y - x) s)) := by
    have he : (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] E) = line x (y - x) := by
      funext s
      rw [AffineMap.lineMap_apply_module', line, add_comm]
    simpa only [he, Function.comp_def] using
      hc.comp_affineMap (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] E)
  have hl := h.le_slope_of_hasDerivAt (by simpa [line] using hx) (by simpa [line] using hy)
    zero_lt_one (variation hf (y - x))
  simp [slope_def_field, line] at hl
  rw [tangent, map_sub]
  linarith

theorem hessian_strict_support (hf : Differentiable ℝ f)
    (hl : ∀ (z w : E), w ≠ 0 → ∀ s, 0 < deriv (deriv (fun a => f (line z w a))) s)
    (hne : x ≠ y) : tangent f x y < f y := by
  have h := hl x (y - x) (sub_ne_zero.mpr hne.symm)
  obtain ⟨s, _, he⟩ := hessian_line_remainder hf
    (x := x) (v := y - x) (fun a => differentiableAt_of_deriv_ne_zero (h a).ne')
  rw [add_sub_cancel] at he
  linarith only [he, h s]

variable [FiniteDimensional ℝ E] {K : Set (Dual E)}

def hessianStep (t : ℝ) (f : E → ℝ) (x y : E) : E :=
  (-t) • vector (fderiv ℝ f y - fderiv ℝ f x)

theorem hessian_step_norm (t : ℝ) (f : E → ℝ) (x y : E) :
    ‖hessianStep t f x y‖ ^ 2 = t ^ 2 * ‖fderiv ℝ f y - fderiv ℝ f x‖ ^ 2 := by
  rw [hessianStep, norm_smul, norm_vector, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]

theorem hessian_step_ne (ht : 0 < t) (hne : fderiv ℝ f y - fderiv ℝ f x ≠ 0) :
    hessianStep t f x y ≠ 0 := by
  apply smul_ne_zero (neg_ne_zero.mpr ht.ne')
  exact norm_ne_zero_iff.mp (by rw [norm_vector]; exact norm_ne_zero_iff.mpr hne)

/-- A single supporting plane at the displaced point suffices to force
curvature in the direction opposite to the difference of gradients. -/
theorem hessian_step_witness (ht : 0 < t) (hf : Differentiable ℝ f)
    (hv : v = hessianStep t f x y) (hs : tangent f x (y + v) ≤ f (y + v))
    (hd : Differentiable ℝ (deriv (fun a => f (line y v a)))) :
    ∃ s ∈ Ioo (0 : ℝ) 1,
      2 * t * (tangent f x y + t / 2 * ‖fderiv ℝ f y - fderiv ℝ f x‖ ^ 2 - f y) ≤
        t * deriv (deriv (fun a => f (line y v a))) s - ‖v‖ ^ 2 := by
  obtain ⟨s, hmem, he⟩ := hessian_line_remainder hf hd
  have hdv : (fderiv ℝ f y - fderiv ℝ f x) v = -t * ‖fderiv ℝ f y - fderiv ℝ f x‖ ^ 2 := by
    rw [hv, hessianStep, map_smul, smul_eq_mul, vector_self]
  have ha : tangent f x (y + v) - tangent f y (y + v) =
      tangent f x y - f y + t * ‖fderiv ℝ f y - fderiv ℝ f x‖ ^ 2 := by
    rw [ContinuousLinearMap.sub_apply] at hdv
    unfold tangent
    rw [add_sub_cancel_left, add_sub_right_comm y v x, map_add]
    linarith only [hdv]
  refine ⟨s, hmem, ?_⟩
  have hn := hessian_step_norm t f x y
  rw [← hv] at hn
  rw [he, hn]
  linarith only [mul_le_mul_of_nonneg_left hs ht.le, congrArg (t * ·) ha]

theorem hessian_gap_of_convex (ht : 0 < t) (hf : Differentiable ℝ f)
    (hc : ConvexOn ℝ univ f)
    (hd : ∀ (z w : E), w ≠ 0 → Differentiable ℝ (deriv (fun a => f (line z w a))))
    (hu : ∀ (z w : E), w ≠ 0 → ∀ s,
      t * deriv (deriv (fun a => f (line z w a))) s ≤ ‖w‖ ^ 2) (x y : E) :
    tangent f x y + t / 2 * ‖fderiv ℝ f y - fderiv ℝ f x‖ ^ 2 ≤ f y := by
  by_cases h : fderiv ℝ f y - fderiv ℝ f x = 0
  · rw [h, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    exact hessian_convex_support (hf x) hc (mem_univ x) (mem_univ y)
  have hv := hessian_step_ne ht h
  obtain ⟨s, _, he⟩ := hessian_step_witness ht hf (x := x) (y := y) rfl
    (hessian_convex_support (hf x) hc (mem_univ _) (mem_univ _)) (hd _ _ hv)
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right
    (he.trans (sub_nonpos.mpr (hu _ _ hv s))) (by positivity))

theorem strict_gap_of_lines (ht : 0 < t) (hf : Differentiable ℝ f)
    (hb : ∀ (z w : E), w ≠ 0 → ∀ s,
      0 < deriv (deriv (fun a => f (line z w a))) s ∧
      t * deriv (deriv (fun a => f (line z w a))) s < ‖w‖ ^ 2)
    (hne : x ≠ y) :
    tangent f x y + t / 2 * ‖fderiv ℝ f y - fderiv ℝ f x‖ ^ 2 < f y := by
  have hl := fun z w hw s => (hb z w hw s).1
  by_cases h : fderiv ℝ f y - fderiv ℝ f x = 0
  · rw [h, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    exact hessian_strict_support hf hl hne
  let v := hessianStep t f x y
  have hv : v ≠ 0 := hessian_step_ne ht h
  have hs : tangent f x (y + v) ≤ f (y + v) := by
    rcases eq_or_ne x (y + v) with e | e
    · rw [e]; simp [tangent]
    exact (hessian_strict_support hf hl e).le
  obtain ⟨s, _, he⟩ := hessian_step_witness ht hf rfl hs
    (fun a => differentiableAt_of_deriv_ne_zero (hl y v hv a).ne')
  exact sub_neg.mp (neg_of_mul_neg_right
    (he.trans_lt (sub_neg.mpr (hb y v hv s).2)) (by positivity))

theorem strict_gap (ht : 0 < t) (hf : ∀ p, TightAt t K f p) (hne : x ≠ y) :
    tangent f x y + t / 2 * ‖fderiv ℝ f y - fderiv ℝ f x‖ ^ 2 < f y :=
  strict_gap_of_lines ht (fun p => differentiable (hf p).1)
    (fun z w hw s => ⟨(hf _).1.positive z w s rfl hw, (hf _).2 z w s rfl hw⟩) hne

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.hessian_first_remainder
#print axioms Kasumi.Impact.Envelope.hessian_remainder
#print axioms Kasumi.Impact.Envelope.hessian_line_remainder
#print axioms Kasumi.Impact.Envelope.hessian_line_diff
#print axioms Kasumi.Impact.Envelope.hessian_convex_support
#print axioms Kasumi.Impact.Envelope.hessian_strict_support
#print axioms Kasumi.Impact.Envelope.hessian_step_norm
#print axioms Kasumi.Impact.Envelope.hessian_step_ne
#print axioms Kasumi.Impact.Envelope.hessian_step_witness
#print axioms Kasumi.Impact.Envelope.hessian_gap_of_convex
#print axioms Kasumi.Impact.Envelope.strict_gap_of_lines
#print axioms Kasumi.Impact.Envelope.strict_gap
