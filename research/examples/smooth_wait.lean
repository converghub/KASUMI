import CoupledElastic
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Smooth waiting times on the full label space. A partition of unity
averages locally admissible choices inside an open error ball. The
tolerance may shrink to zero at infinity; the given data only need to be
continuous, and may attain both endpoints of the allowed interval. -/
noncomputable section
namespace Kasumi.Selection
open Coupled Set Filter
open scoped Manifold ContDiff Topology

/-- Approximation within a convex range, even when the target has values
on the boundary. The bound is strict, with a local tolerance. -/
theorem smooth_selection {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set F} (hd : Convex ℝ D) {θ : E → F} (hc : Continuous θ)
    (hh : ∀ y, θ y ∈ closure D) {ε : E → ℝ}
    (hu : Continuous ε) (he : ∀ y, 0 < ε y) :
    ∃ η : E → F, ContDiff ℝ ∞ η ∧ (∀ y, η y ∈ D) ∧ ∀ y, dist (η y) (θ y) < ε y := by
  let A := fun y => D ∩ Metric.ball (θ y) (ε y)
  have convex : ∀ y, Convex ℝ (A y) := fun _ => hd.inter (convex_ball _ _)
  have local_mem : ∀ x : E, ∃ c : F, ∀ᶠ y in 𝓝 x, c ∈ A y := by
    intro x
    obtain ⟨c, h₁, h₂⟩ := mem_closure_iff.mp (hh x) _ Metric.isOpen_ball
      (Metric.mem_ball_self (he x))
    have h : ∀ᶠ y in 𝓝 x, dist c (θ y) < ε y :=
      (isOpen_lt (continuous_const.dist hc) hu).mem_nhds h₁
    exact ⟨c, h.mono fun _ hy => ⟨h₂, hy⟩⟩
  obtain ⟨η, hη⟩ := exists_smooth_forall_mem_convex_of_local_const 𝓘(ℝ, E) convex local_mem
  exact ⟨η, contMDiff_iff_contDiff.mp η.contMDiff, fun y => (hη y).1, fun y => (hη y).2⟩

/-- A label-dependent delay can be smoothed strictly inside its range. -/
theorem smooth_delay {θ : Vec → ℝ} (hc : Continuous θ)
    (hh : ∀ y, θ y ∈ Icc (0:ℝ) (1/4)) {ε : Vec → ℝ}
    (hu : Continuous ε) (he : ∀ y, 0 < ε y) :
    ∃ η : Vec → ℝ, ContDiff ℝ ∞ η ∧ (∀ y, η y ∈ Ioo (0:ℝ) (1/4)) ∧
      ∀ y, |η y - θ y| < ε y := by
  have hr : ∀ y, θ y ∈ closure (Ioo (0:ℝ) (1/4)) := by
    rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1/4)]
    exact hh
  simpa only [Real.dist_eq] using smooth_selection (convex_Ioo _ _) hc hr hu he

/-- Global uniform version for the constitutive law. -/
theorem approximate {θ : Vec → ℝ} (hc : Continuous θ)
    (hh : ∀ y, θ y ∈ Icc (0:ℝ) (1/4)) {ε : ℝ} (he : 0 < ε) :
    ∃ η : Vec → ℝ, ContDiff ℝ 1 η ∧ (∀ y, η y ∈ Icc (0:ℝ) (1/4)) ∧
      ∀ y, |η y - θ y| ≤ ε := by
  obtain ⟨η, hη, hr, hε⟩ := smooth_delay hc hh continuous_const (fun _ => he)
  have h₁ : ContDiff ℝ 1 η := by simpa using contDiff_infty.mp hη 1
  exact ⟨η, h₁, fun y => Ioo_subset_Icc_self (hr y), fun y => (hε y).le⟩

end Kasumi.Selection
end

#print axioms Kasumi.Selection.smooth_selection
#print axioms Kasumi.Selection.smooth_delay
#print axioms Kasumi.Selection.approximate
