import ImpactEntropicPhase

/-! Endpoint-aware entropy calibration. At g = 1 use a genuine
derivative to extend the secant. At gx = 1 the extension is zero.
Neither value by itself asserts attainability by an allowed gas. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Set Echo

def leftLimit (o : Shot) := unitFlux o * ((halfWidth o)^2 * Wp (halfWidth o) +
  halfWidth o * L (halfWidth o))

def closed (o : Shot) := Function.update (fluxAt o) (halfWidth o) (leftLimit o)
def vertex (o : Shot) := peak (halfWidth o)

variable {o : Shot} {y : ℝ} {a : Fluid}

theorem vertex_bounds (o : Shot) : halfWidth o ≤ vertex o ∧ vertex o < 1 :=
  ⟨(peak_bounds (positive o) (width_bound o)).1,(peak_bounds (positive o) (width_bound o)).2.2.1⟩

theorem vertex_eq (o : Shot) : vertex o = halfWidth o ↔ inflection ≤ halfWidth o := by
  refine ⟨fun h => ?_,peak_low⟩
  exact ((peak_bounds (positive o) (width_bound o)).2.1).trans_eq h

theorem closed_left (o : Shot) : closed o (halfWidth o) = leftLimit o := by
  rw [closed,Function.update_self]

theorem closed_interior (hy : halfWidth o < y) : closed o y = fluxAt o y := by
  rw [closed,Function.update_of_ne hy.ne']

theorem closed_right (o : Shot) : closed o 1 = 0 := by
  rw [closed_interior (width_bound o),fluxAt,secant_cap (positive o) (width_bound o),mul_zero]

theorem closed_at (ha : Fits o a) : closed o (coordinateOf o a) = a.production o.d := by
  rw [closed_interior (point_bounds ha).1,at_point ha]

theorem closed_continuous (hy : halfWidth o ≤ y) : ContinuousAt (closed o) y := by
  rcases hy.eq_or_lt with rfl|hy
  · rw [closed,continuousAt_update_same]
    have h := W_deriv (positive o) (width_bound o)
    rw [hasDerivAt_iff_tendsto_slope,slope_fun_def_field] at h
    exact ((h.const_mul ((halfWidth o)^2)).add_const
      (halfWidth o * L (halfWidth o))).const_mul (unitFlux o)
  have h : ContinuousAt (fluxAt o) y := continuousAt_const.mul (secant_continuous (positive o) hy)
  exact h.congr ((eventually_gt_nhds hy).mono fun _ ht => (closed_interior ht).symm)

theorem closed_deriv (hy : halfWidth o < y) (hu : y < 1) :
    deriv (closed o) y = unitFlux o * ((halfWidth o)^2 *
      (intercept (halfWidth o) y / (y-halfWidth o)^2)) := by
  have h := (secant_deriv (positive o) hy hu).const_mul (unitFlux o)
  exact (h.congr_of_eventuallyEq ((eventually_gt_nhds hy).mono
    fun _ ht => closed_interior ht)).deriv

theorem closed_rising (o : Shot) : StrictMonoOn (closed o) (Icc (halfWidth o) (vertex o)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun _ ht => (closed_continuous ht.1).continuousWithinAt)
  intro t ht
  rw [interior_Icc] at ht
  rw [closed_deriv ht.1 (ht.2.trans (vertex_bounds o).2)]
  exact mul_pos (unit_positive o) (mul_pos (sq_pos_of_pos (positive o))
    (div_pos (intercept_left (positive o) ht.1 ht.2) (sq_pos_of_pos (sub_pos.mpr ht.1))))

theorem closed_falling (o : Shot) : StrictAntiOn (closed o) (Icc (vertex o) 1) := by
  have he := (vertex_bounds o).1
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun _ ht => (closed_continuous (he.trans ht.1)).continuousWithinAt)
  intro t ht
  rw [interior_Icc] at ht
  have h := he.trans_lt ht.1
  rw [closed_deriv h ht.2]
  exact mul_neg_of_pos_of_neg (unit_positive o) (mul_neg_of_pos_of_neg (sq_pos_of_pos (positive o))
    (div_neg_of_neg_of_pos (intercept_right (positive o) (width_bound o) ht.1 ht.2)
      (sq_pos_of_pos (sub_pos.mpr h))))

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.vertex_bounds
#print axioms Kasumi.Impact.Entropic.vertex_eq
#print axioms Kasumi.Impact.Entropic.closed_left
#print axioms Kasumi.Impact.Entropic.closed_interior
#print axioms Kasumi.Impact.Entropic.closed_right
#print axioms Kasumi.Impact.Entropic.closed_at
#print axioms Kasumi.Impact.Entropic.closed_continuous
#print axioms Kasumi.Impact.Entropic.closed_deriv
#print axioms Kasumi.Impact.Entropic.closed_rising
#print axioms Kasumi.Impact.Entropic.closed_falling
