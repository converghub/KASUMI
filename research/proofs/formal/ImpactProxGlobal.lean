import ImpactProxInverse

/-! Strong monotonicity gives a closed range. The inverse function theorem makes it
open. Every point therefore has a unique representation by the forward shift. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {K : Set (Dual E)} {f : E → ℝ} {p : E} {t : ℝ}

theorem prox_mono (hf : Good K f) (x y : E) :
    0 ≤ ⟪proxGrad f x - proxGrad f y, x - y⟫ := by
  by_cases he : x = y
  · simp [he]
  have hx := strict_support (convex_univ (𝕜 := ℝ) (E := E))
    (fun z _ => hf z) (mem_univ x) (mem_univ y) he
  have hy := strict_support (convex_univ (𝕜 := ℝ) (E := E))
    (fun z _ => hf z) (mem_univ y) (mem_univ x) (Ne.symm he)
  rw [tangent, ← neg_sub, map_neg] at hx
  rw [tangent] at hy
  rw [inner_sub_left, proxGrad, proxGrad, vector_inner, vector_inner]
  linarith only [hx, hy]

theorem prox_expanding (ht : 0 < t) (hf : Good K f) :
    AntilipschitzWith 1 (proxShift t f) := by
  refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
  rw [dist_eq_norm_sub, NNReal.coe_one, one_mul, dist_eq_norm_sub]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [proxShift, proxShift, add_sub_add_comm, ← smul_sub, norm_add_sq_real,
    real_inner_smul_right, real_inner_comm]
  exact le_trans (le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (mul_nonneg ht.le (prox_mono hf x y))))
    (le_add_of_nonneg_right (sq_nonneg _))

theorem prox_closed_range (ht : 0 < t) (hf : Good K f) :
    IsClosed (range (proxShift t f)) := by
  have hc : Continuous (proxShift t f) :=
    continuous_iff_continuousAt.mpr fun x => (prox_smooth_shift (hf x).smooth t).continuousAt
  refine isClosed_of_closure_subset fun x hx => ?_
  have hk : IsCompact (proxShift t f ⁻¹' Metric.closedBall x 1) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨Metric.isClosed_closedBall.preimage hc,
      (prox_expanding ht hf).isBounded_preimage Metric.isBounded_closedBall⟩
  have hcl := (hk.image hc).isClosed
  rw [image_preimage_eq_inter_range, inter_comm] at hcl
  have hb : ∀ᶠ y in 𝓝 x, y ∈ Metric.closedBall x 1 :=
    Metric.closedBall_mem_nhds x zero_lt_one
  exact (hcl.closure_subset (mem_closure_iff_frequently.mpr
    ((mem_closure_iff_frequently.mp hx).and_eventually hb))).1

theorem prox_shift_bijective (ht : 0 < t) (hf : Good K f) :
    Function.Bijective (proxShift t f) := by
  choose A hA using fun p => prox_strict_equiv (hf p).smooth (prox_forward_regular ht (hf p))
  have ho := isOpenMap_of_hasStrictFDerivAt_equiv hA
  have hcl : IsClopen (range (proxShift t f)) := ⟨prox_closed_range ht hf, ho.isOpen_range⟩
  exact ⟨(prox_expanding ht hf).injective, range_eq_univ.mp (hcl.eq_univ (range_nonempty _))⟩

def proxEnvelope (t : ℝ) (f : E → ℝ) : E → ℝ :=
  proxLift t f ∘ Function.invFun (proxShift t f)

theorem prox_envelope_eq (ht : 0 < t) (hf : Good K f) (p : E) :
    proxEnvelope t f (proxShift t f p) = proxLift t f p := by
  exact congrArg (proxLift t f) (Function.leftInverse_invFun (prox_shift_bijective ht hf).1 p)

theorem prox_envelope_deriv (ht : 0 < t) (hf : Good K f) (p : E) :
    ContDiffAt ℝ (⊤ : ℕ∞) (proxEnvelope t f) (proxShift t f p) ∧
    fderiv ℝ (proxEnvelope t f) (proxShift t f p) = fderiv ℝ f p :=
  prox_transport (hf p).smooth (prox_forward_regular ht (hf p))
    (Eventually.of_forall (Function.leftInverse_invFun (prox_shift_bijective ht hf).1))

theorem prox_envelope_tight (ht : 0 < t) (hf : Good K f) (x : E) :
    TightAt t K (proxEnvelope t f) x := by
  obtain ⟨p, rfl⟩ := (prox_shift_bijective ht hf).2 x
  exact prox_transport_tight ht (hf p) (prox_envelope_deriv ht hf p).1
    (Eventually.of_forall fun y => (prox_envelope_deriv ht hf y).2)

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.prox_mono
#print axioms Kasumi.Impact.Envelope.prox_expanding
#print axioms Kasumi.Impact.Envelope.prox_closed_range
#print axioms Kasumi.Impact.Envelope.prox_shift_bijective
#print axioms Kasumi.Impact.Envelope.prox_envelope_eq
#print axioms Kasumi.Impact.Envelope.prox_envelope_deriv
#print axioms Kasumi.Impact.Envelope.prox_envelope_tight
