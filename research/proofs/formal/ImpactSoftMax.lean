import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A smooth convex maximum with exact agreement outside a strip.
The derivative of the regularized positive part is a symmetric transition.
Its reflection identity fixes both affine tails without an offset. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open MeasureTheory Set Filter

def gate (δ u : ℝ) : ℝ := Real.smoothTransition ((u + δ) / (2 * δ))

def primitive (δ u : ℝ) : ℝ := ∫ v in -δ..u, gate δ v

def join (δ x y : ℝ) : ℝ := y + primitive δ (x - y)

def weight (δ x y : ℝ) : ℝ := gate δ (x - y)

def curvature (δ x y : ℝ) : ℝ := deriv (gate δ) (x - y)

theorem glue_mono : Monotone expNegInvGlue := by
  intro x y h
  rcases le_or_gt x 0 with hx | hx
  · rw [expNegInvGlue.zero_of_nonpos hx]
    exact expNegInvGlue.nonneg _
  simp only [expNegInvGlue, if_neg hx.not_le, if_neg (hx.trans_le h).not_le]
  exact Real.exp_le_exp.mpr (neg_le_neg (inv_anti₀ hx h))

theorem transition_mono : Monotone Real.smoothTransition := by
  intro x y h
  rw [Real.smoothTransition, Real.smoothTransition,
    div_le_div_iff₀ (Real.smoothTransition.pos_denom x) (Real.smoothTransition.pos_denom y),
    mul_add, mul_add, mul_comm (expNegInvGlue y) (expNegInvGlue x)]
  exact add_le_add_left (mul_le_mul (glue_mono h) (glue_mono (sub_le_sub_left h 1))
    (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)) _

theorem transition_reflect (x : ℝ) :
    Real.smoothTransition x + Real.smoothTransition (1 - x) = 1 := by
  rw [Real.smoothTransition, Real.smoothTransition, sub_sub_cancel,
    add_comm (expNegInvGlue (1 - x)), ← add_div,
    div_self (Real.smoothTransition.pos_denom x).ne']

theorem gate_mono {δ : ℝ} (hδ : 0 < δ) : Monotone (gate δ) := by
  intro x y h
  exact transition_mono (div_le_div_of_nonneg_right (add_le_add_right h δ) (by positivity))

theorem gate_reflect {δ : ℝ} (hδ : 0 < δ) (u : ℝ) : gate δ u + gate δ (-u) = 1 := by
  have he : (-u + δ) / (2 * δ) = 1 - (u + δ) / (2 * δ) := by
    field_simp
    ring
  rw [gate, gate, he]
  exact transition_reflect _

theorem gate_smooth {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ (⊤ : ℕ∞) (gate δ) :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_id.add contDiff_const).div contDiff_const (fun _ => (by positivity : 2 * δ ≠ 0)))

theorem primitive_deriv {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    HasDerivAt (primitive δ) (gate δ u) u := by
  have hc := (gate_smooth hδ).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (-δ) u)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem primitive_smooth {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ (⊤ : ℕ∞) (primitive δ) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun u => (primitive_deriv hδ u).differentiableAt, ?_⟩
  rw [show deriv (primitive δ) = gate δ from funext fun u => (primitive_deriv hδ u).deriv]
  exact gate_smooth hδ

theorem join_smooth {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => join δ p.1 p.2) :=
  contDiff_snd.add ((primitive_smooth hδ).comp (contDiff_fst.sub contDiff_snd))

theorem weight_mem {δ : ℝ} (hδ : 0 < δ) (x y : ℝ) : weight δ x y ∈ Icc (0 : ℝ) 1 := by
  refine ⟨Real.smoothTransition.nonneg _, ?_⟩
  rw [weight, ← gate_reflect hδ (x - y)]
  exact le_add_of_nonneg_right (Real.smoothTransition.nonneg _)

theorem gate_deriv {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    HasDerivAt (gate δ) (deriv (gate δ) u) u :=
  (contDiff_infty_iff_deriv.mp (gate_smooth hδ) |>.1 u).hasDerivAt

theorem curvature_nonneg {δ : ℝ} (hδ : 0 < δ) (x y : ℝ) : 0 ≤ curvature δ x y := by
  refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope.mp (gate_deriv hδ (x - y))) ?_
  refine Eventually.of_forall fun v => ?_
  rw [slope_def_field]
  rcases le_total (x - y) v with h | h
  · exact div_nonneg (sub_nonneg.mpr (gate_mono hδ h)) (sub_nonneg.mpr h)
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (gate_mono hδ h)) (sub_nonpos.mpr h)

theorem join_deriv {δ t a b : ℝ} {f g : ℝ → ℝ} (hδ : 0 < δ)
    (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) :
    HasDerivAt (fun s => join δ (f s) (g s))
      (weight δ (f t) (g t) * a + (1 - weight δ (f t) (g t)) * b) t := by
  apply (hg.add ((primitive_deriv hδ (f t - g t)).comp t (hf.sub hg))).congr_deriv
  rw [weight]
  ring

theorem weight_deriv {δ t a b : ℝ} {f g : ℝ → ℝ} (hδ : 0 < δ)
    (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) :
    HasDerivAt (fun s => weight δ (f s) (g s))
      (curvature δ (f t) (g t) * (a - b)) t :=
  (gate_deriv hδ (f t - g t)).comp t (hf.sub hg)

theorem primitive_reflect {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    primitive δ u - primitive δ (-u) = u := by
  let F : ℝ → ℝ := fun t => primitive δ t - primitive δ (-t) - t
  have hd (t : ℝ) : HasDerivAt F 0 t := by
    apply (((primitive_deriv hδ t).sub
      ((primitive_deriv hδ (-t)).comp t (hasDerivAt_id' t).neg)).sub
        (hasDerivAt_id' t)).congr_deriv
    linarith only [gate_reflect hδ t]
  have he := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) u 0
  simpa [F, sub_eq_zero] using he

theorem join_comm {δ : ℝ} (hδ : 0 < δ) (x y : ℝ) : join δ x y = join δ y x := by
  have he := primitive_reflect hδ (x - y)
  rw [neg_sub] at he
  rw [join, join]
  linarith only [he]

theorem primitive_zero {δ u : ℝ} (hδ : 0 < δ) (hu : u ≤ -δ) : primitive δ u = 0 := by
  have he : EqOn (gate δ) (fun _ => (0 : ℝ)) (uIcc (-δ) u) := by
    rw [uIcc_of_ge hu]
    intro v hv
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith only [hv.2]) (by positivity))
  rw [primitive, intervalIntegral.integral_congr he, intervalIntegral.integral_zero]

theorem join_right {δ x y : ℝ} (hδ : 0 < δ) (h : x + δ ≤ y) : join δ x y = y := by
  rw [join, primitive_zero hδ (by linarith), add_zero]

theorem join_left {δ x y : ℝ} (hδ : 0 < δ) (h : y + δ ≤ x) : join δ x y = x := by
  rw [join_comm hδ, join_right hδ h]

theorem primitive_mono {δ : ℝ} (hδ : 0 < δ) : Monotone (primitive δ) :=
  monotone_of_hasDerivAt_nonneg (primitive_deriv hδ) (fun _ => Real.smoothTransition.nonneg _)

theorem primitive_nonneg {δ : ℝ} (hδ : 0 < δ) (u : ℝ) : 0 ≤ primitive δ u := by
  rcases le_total u (-δ) with hu | hu
  · exact (primitive_zero hδ hu).ge
  exact (primitive_zero hδ le_rfl).symm.le.trans (primitive_mono hδ hu)

theorem primitive_half {δ : ℝ} (hδ : 0 < δ) : primitive δ 0 ≤ δ / 2 := by
  have h := gate_reflect hδ 0
  rw [neg_zero] at h
  have hi := intervalIntegral.integral_mono_on (neg_nonpos.mpr hδ.le)
    ((gate_smooth hδ).continuous.intervalIntegrable (-δ) 0)
    (intervalIntegrable_const (c := gate δ 0) (μ := volume)) (fun _ hv => gate_mono hδ hv.2)
  rw [intervalIntegral.integral_const, smul_eq_mul, show gate δ 0 = 1 / 2 by linarith only [h]] at hi
  exact hi.trans_eq (by ring)

theorem join_error {δ : ℝ} (hδ : 0 < δ) (x y : ℝ) :
    join δ x y - max x y = primitive δ (-|x - y|) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h), neg_neg, join, add_sub_cancel_left]
  rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h), neg_sub, join_comm hδ, join,
    add_sub_cancel_left]

/-- The uniform error is attained on the diagonal. -/
theorem join_uniform_iff {δ ε : ℝ} (hδ : 0 < δ) :
    (∀ x y : ℝ, join δ x y ≤ max x y + ε) ↔ primitive δ 0 ≤ ε := by
  constructor
  · intro h
    simpa [join] using h 0 0
  intro h x y
  have hu := (primitive_mono hδ (neg_nonpos.mpr (abs_nonneg (x - y)))).trans h
  linarith only [join_error hδ x y, hu]

theorem join_half_bounds {δ : ℝ} (hδ : 0 < δ) (x y : ℝ) :
    max x y ≤ join δ x y ∧ join δ x y ≤ max x y + δ / 2 := by
  refine ⟨sub_nonneg.mp ?_, (join_uniform_iff hδ).mpr (primitive_half hδ) x y⟩
  rw [join_error hδ]
  exact primitive_nonneg hδ _

theorem join_bounds {δ : ℝ} (hδ : 0 < δ) (x y : ℝ) :
    max x y ≤ join δ x y ∧ join δ x y ≤ max x y + δ := by
  obtain ⟨hl,hu⟩ := join_half_bounds hδ x y
  exact ⟨hl, hu.trans (add_le_add_left (half_le_self hδ.le) _)⟩

theorem primitive_convex {δ : ℝ} (hδ : 0 < δ) : ConvexOn ℝ univ (primitive δ) := by
  have hs {a b : ℝ} (h : a < b) := exists_hasDerivAt_eq_slope (primitive δ) (gate δ)
    h (primitive_smooth hδ).continuous.continuousOn (fun t _ => primitive_deriv hδ t)
  refine convexOn_of_slope_mono_adjacent convex_univ ?_
  intro x y z _ _ hxy hyz
  obtain ⟨u,hu,heu⟩ := hs hxy
  obtain ⟨v,hv,hev⟩ := hs hyz
  rw [← heu, ← hev]
  exact gate_mono hδ (hu.2.trans hv.1).le

theorem join_convex {δ : ℝ} (hδ : 0 < δ) :
    ConvexOn ℝ univ (fun p : ℝ × ℝ => join δ p.1 p.2) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have h := (primitive_convex hδ).2 (mem_univ (x.1 - x.2)) (mem_univ (y.1 - y.2)) ha hb hab
  simp only [join, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h ⊢
  rw [show a * x.1 + b * y.1 - (a * x.2 + b * y.2) = a * (x.1 - x.2) + b * (y.1 - y.2)
      by ring]
  exact (add_le_add_left h _).trans_eq (by ring)

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.glue_mono
#print axioms Kasumi.Impact.Envelope.transition_mono
#print axioms Kasumi.Impact.Envelope.transition_reflect
#print axioms Kasumi.Impact.Envelope.gate_mono
#print axioms Kasumi.Impact.Envelope.gate_reflect
#print axioms Kasumi.Impact.Envelope.gate_smooth
#print axioms Kasumi.Impact.Envelope.primitive_deriv
#print axioms Kasumi.Impact.Envelope.primitive_smooth
#print axioms Kasumi.Impact.Envelope.join_smooth
#print axioms Kasumi.Impact.Envelope.weight_mem
#print axioms Kasumi.Impact.Envelope.gate_deriv
#print axioms Kasumi.Impact.Envelope.curvature_nonneg
#print axioms Kasumi.Impact.Envelope.join_deriv
#print axioms Kasumi.Impact.Envelope.weight_deriv
#print axioms Kasumi.Impact.Envelope.primitive_reflect
#print axioms Kasumi.Impact.Envelope.join_comm
#print axioms Kasumi.Impact.Envelope.primitive_zero
#print axioms Kasumi.Impact.Envelope.join_right
#print axioms Kasumi.Impact.Envelope.join_left
#print axioms Kasumi.Impact.Envelope.primitive_mono
#print axioms Kasumi.Impact.Envelope.primitive_nonneg
#print axioms Kasumi.Impact.Envelope.primitive_half
#print axioms Kasumi.Impact.Envelope.join_error
#print axioms Kasumi.Impact.Envelope.join_uniform_iff
#print axioms Kasumi.Impact.Envelope.join_half_bounds
#print axioms Kasumi.Impact.Envelope.join_bounds
#print axioms Kasumi.Impact.Envelope.primitive_convex
#print axioms Kasumi.Impact.Envelope.join_convex
