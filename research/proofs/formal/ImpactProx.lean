import ImpactProxGlobal

/-! The Moreau envelope is attained at a unique point. Its gradient and the
gradient of the local inverse construction stay in the prescribed set. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {K : Set (Dual E)} {f : E → ℝ} {p : E} {t : ℝ}

theorem prox_objective_gap (ht : 0 < t) (f : E → ℝ) (p y : E) :
    f y + ‖proxShift t f p - y‖ ^ 2 / (2 * t) =
      proxLift t f p + (f y - tangent f p y) + ‖y - p‖ ^ 2 / (2 * t) := by
  have he : proxShift t f p - y = t • proxGrad f p - (y - p) := by
    unfold proxShift
    abel
  rw [he, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht.le, real_inner_smul_left,
    proxLift, tangent, proxGrad, vector_inner]
  field_simp
  ring

theorem prox_unique_minimum (ht : 0 < t) (hf : Good K f) (p y : E) (hne : p ≠ y) :
    proxEnvelope t f (proxShift t f p) < f y + ‖proxShift t f p - y‖ ^ 2 / (2 * t) := by
  have hs := strict_support (convex_univ (𝕜 := ℝ) (E := E))
    (fun z _ => hf z) (mem_univ p) (mem_univ y) hne
  rw [prox_envelope_eq ht hf, prox_objective_gap ht]
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (sub_pos.mpr hs))
    (le_add_of_nonneg_right (by positivity))

theorem prox_envelope_infimum (ht : 0 < t) (hf : Good K f) (x : E) :
    proxEnvelope t f x = ⨅ y : E, f y + ‖x - y‖ ^ 2 / (2 * t) := by
  obtain ⟨p, rfl⟩ := (prox_shift_bijective ht hf).2 x
  have he : f p + ‖proxShift t f p - p‖ ^ 2 / (2 * t) =
      proxEnvelope t f (proxShift t f p) := by
    rw [prox_envelope_eq ht hf, prox_objective_gap ht]
    simp [tangent]
  symm
  apply IsLeast.csInf_eq
  refine ⟨⟨p, he⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  by_cases h : p = y
  · subst y
    exact he.ge
  exact (prox_unique_minimum ht hf p y h).le

theorem forward_prox (ht : 0 < t) (hf : Good K f) :
    ∃ g, (∀ p, TightAt t K g p) ∧ ∀ p,
      g (p + t • vector (fderiv ℝ f p)) = f p + t / 2 * ‖fderiv ℝ f p‖ ^ 2 ∧
      fderiv ℝ g (p + t • vector (fderiv ℝ f p)) = fderiv ℝ f p := by
  refine ⟨proxEnvelope t f, prox_envelope_tight ht hf,
    fun p => ⟨?_, (prox_envelope_deriv ht hf p).2⟩⟩
  simpa only [proxShift, proxLift, proxGrad, norm_vector] using prox_envelope_eq ht hf p

theorem backward_prox (ht : 0 < t) (hf : ∀ᶠ y in 𝓝 p, TightAt t K f y) :
    ∃ g, Germ K g (p - t • vector (fderiv ℝ f p)) ∧ ∀ᶠ y in 𝓝 p,
      g (y - t • vector (fderiv ℝ f y)) = f y - t / 2 * ‖fderiv ℝ f y‖ ^ 2 ∧
      fderiv ℝ g (y - t • vector (fderiv ℝ f y)) = fderiv ℝ f y := by
  have hp := hf.self_of_nhds
  obtain ⟨A, hA⟩ := prox_strict_equiv hp.1.smooth (prox_backward_regular hp)
  let r := hA.localInverse (proxShift (-t) f) A p
  let g := proxLift (-t) f ∘ r
  have hl : ∀ᶠ y in 𝓝 p, r (proxShift (-t) f y) = y := hA.eventually_left_inverse
  have hg : ∀ᶠ y in 𝓝 p,
      ContDiffAt ℝ (⊤ : ℕ∞) g (proxShift (-t) f y) ∧
      fderiv ℝ g (proxShift (-t) f y) = fderiv ℝ f y := by
    filter_upwards [hf, hl.eventually_nhds] with y hy hly
    exact prox_transport hy.1.smooth (prox_backward_regular hy) hly
  have hgood : Germ K g (proxShift (-t) f p) := by
    unfold Germ
    rw [← hA.map_nhds_eq_of_equiv, eventually_map]
    filter_upwards [hf, hg, hg.eventually_nhds] with y hy hgy hnear
    exact prox_transport_good hy.1 (prox_backward_regular hy)
      (fun _ hv => prox_backward_lower ht hy hv) hgy.1 (hnear.mono fun _ hz => hz.2)
  refine ⟨g, ?_, ?_⟩
  · simpa only [proxShift, proxGrad, neg_smul, sub_eq_add_neg] using hgood
  filter_upwards [hl, hg] with y hly hgy
  have he : g (proxShift (-t) f y) = proxLift (-t) f y := congrArg (proxLift (-t) f) hly
  simpa only [proxShift, proxGrad, proxLift, norm_vector, neg_smul, sub_eq_add_neg,
    neg_div, neg_mul] using And.intro he hgy.2

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.prox_objective_gap
#print axioms Kasumi.Impact.Envelope.prox_unique_minimum
#print axioms Kasumi.Impact.Envelope.prox_envelope_infimum
#print axioms Kasumi.Impact.Envelope.forward_prox
#print axioms Kasumi.Impact.Envelope.backward_prox
