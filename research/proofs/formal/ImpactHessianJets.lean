import ImpactHessianRegion
import ImpactHessianGap

/-! The two jets are forced even by equality of values on the rectangle.
Their ordinary supporting planes separate strictly, yet the upper curvature
bound is incompatible with these jets. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Set
open scoped RealInnerProductSpace

def HessianFits (f : Plane → ℝ) : Prop :=
  ∀ p ∈ ({pair 1 0, pair 2 0} : Set Plane),
    f p = hessianExample p ∧ fderiv ℝ f p = fderiv ℝ hessianExample p

theorem hessian_distinct : pair 1 0 ≠ pair 2 0 := by
  intro h
  have he := congrArg (fun z : Plane => z 0) h
  norm_num [fst] at he

theorem hessian_ordinary_support {p q : Plane} (hp : p ∈ hessianBox) (hq : q ∈ hessianBox)
    (hne : p ≠ q) : tangent hessianExample p q < hessianExample q :=
  strict_support hessian_box_convex (fun _ h => (hessian_tight (hessian_box_subset h)).1)
    hp hq hne

theorem hessian_dual_norm (L : Dual Plane) :
    ‖L‖ ^ 2 = (L (pair 1 0)) ^ 2 + (L (pair 0 1)) ^ 2 := by
  rw [← norm_vector, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, ← vector_inner, ← vector_inner]
  simp [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply', fst, snd]

variable {f : Plane → ℝ}

theorem hessian_box_deriv {p : Plane} (hd : DifferentiableAt ℝ f p)
    (he : EqOn f hessianExample hessianBox) (hp : p ∈ hessianBox) :
    fderiv ℝ f p = fderiv ℝ hessianExample p := by
  have hu := uniqueDiffOn_convex hessian_box_convex hessian_box_interior p hp
  have hg := (hessian_smooth.differentiable (by norm_num) p).hasFDerivAt
  exact hu.eq hd.hasFDerivAt.hasFDerivWithinAt (hg.hasFDerivWithinAt.congr he (he hp))

theorem hessian_box_jets (hd : Differentiable ℝ f) (he : EqOn f hessianExample hessianBox) :
    HessianFits f := by
  intro p hp
  have h : p ∈ hessianBox := by
    rcases (show p = pair 1 0 ∨ p = pair 2 0 by simpa using hp) with rfl | rfl
    · exact hessian_endpoints.1
    · exact hessian_endpoints.2
  exact ⟨he h, hessian_box_deriv (hd p) he h⟩

theorem hessian_jet_data (hj : HessianFits f) :
    f (pair 2 0) - tangent f (pair 1 0) (pair 2 0) = 2 / 9 ∧
      ‖fderiv ℝ f (pair 2 0) - fderiv ℝ f (pair 1 0)‖ ^ 2 = 181 / 400 := by
  obtain ⟨hp, hdp⟩ := hj (pair 1 0) (by simp)
  obtain ⟨hq, hdq⟩ := hj (pair 2 0) (by simp)
  rw [tangent, hp, hq, hdp, hdq, hessian_dual_norm]
  simp only [ContinuousLinearMap.sub_apply, hessian_gradient, hessianDx, hessianDs,
    PiLp.sub_apply, hessianExample, fst, snd]
  norm_num

theorem hessian_gap_violation (hj : HessianFits f) :
    f (pair 2 0) + 29 / 7200 =
      tangent f (pair 1 0) (pair 2 0) +
        1 / 2 * ‖fderiv ℝ f (pair 2 0) - fderiv ℝ f (pair 1 0)‖ ^ 2 := by
  obtain ⟨h, h'⟩ := hessian_jet_data hj
  linarith only [h, h']

theorem hessian_no_tight_jets (K : Set (Dual Plane)) :
    ¬ ∃ g : Plane → ℝ, (∀ p, TightAt 1 K g p) ∧ HessianFits g := by
  rintro ⟨g, hg, hj⟩
  linarith only [hessian_gap_violation hj, strict_gap zero_lt_one hg hessian_distinct]

theorem hessian_no_line_extension :
    ¬ ∃ g : Plane → ℝ, Differentiable ℝ g ∧
      (∀ (z v : Plane), v ≠ 0 → ∀ s, 0 < deriv (deriv (fun a => g (line z v a))) s ∧
        deriv (deriv (fun a => g (line z v a))) s < ‖v‖ ^ 2) ∧
      EqOn g hessianExample hessianBox := by
  rintro ⟨g, hg, hb, he⟩
  have hj := hessian_box_jets hg he
  have h := strict_gap_of_lines zero_lt_one hg
    (by simpa only [one_mul] using hb) hessian_distinct
  linarith only [h, hessian_gap_violation hj]

theorem hessian_no_tight_extension (K : Set (Dual Plane)) :
    ¬ ∃ g : Plane → ℝ, (∀ p, TightAt 1 K g p) ∧ EqOn g hessianExample hessianBox := by
  rintro ⟨g, hg, he⟩
  exact hessian_no_tight_jets K
    ⟨g, hg, hessian_box_jets (fun p => differentiable (hg p).1) he⟩

theorem hessian_no_convex_jets :
    ¬ ∃ g : Plane → ℝ, Differentiable ℝ g ∧ ConvexOn ℝ univ g ∧
      (∀ (z v : Plane), v ≠ 0 → Differentiable ℝ (deriv (fun a => g (line z v a)))) ∧
      (∀ (z v : Plane), v ≠ 0 → ∀ s, deriv (deriv (fun a => g (line z v a))) s ≤ ‖v‖ ^ 2) ∧
      HessianFits g := by
  rintro ⟨g, hg, hc, hd, hu, hj⟩
  have h := hessian_gap_of_convex zero_lt_one hg hc hd
    (by simpa only [one_mul] using hu) (pair 1 0) (pair 2 0)
  linarith only [h, hessian_gap_violation hj]

theorem hessian_no_c2_extension :
    ¬ ∃ g : Plane → ℝ, ContDiff ℝ 2 g ∧ ConvexOn ℝ univ g ∧
      (∀ (z v : Plane), v ≠ 0 → ∀ s, deriv (deriv (fun a => g (line z v a))) s ≤ ‖v‖ ^ 2) ∧
      EqOn g hessianExample hessianBox := by
  rintro ⟨g, hg, hc, hu, he⟩
  have hd := hg.differentiable (by norm_num)
  exact hessian_no_convex_jets
    ⟨g, hd, hc, fun z v _ => hessian_line_diff hg z v, hu, hessian_box_jets hd he⟩

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.hessian_distinct
#print axioms Kasumi.Impact.Envelope.hessian_ordinary_support
#print axioms Kasumi.Impact.Envelope.hessian_dual_norm
#print axioms Kasumi.Impact.Envelope.hessian_box_deriv
#print axioms Kasumi.Impact.Envelope.hessian_box_jets
#print axioms Kasumi.Impact.Envelope.hessian_jet_data
#print axioms Kasumi.Impact.Envelope.hessian_gap_violation
#print axioms Kasumi.Impact.Envelope.hessian_no_tight_jets
#print axioms Kasumi.Impact.Envelope.hessian_no_line_extension
#print axioms Kasumi.Impact.Envelope.hessian_no_tight_extension
#print axioms Kasumi.Impact.Envelope.hessian_no_convex_jets
#print axioms Kasumi.Impact.Envelope.hessian_no_c2_extension
