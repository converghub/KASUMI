import EvolveMotionFlow
import CoupledElastic

/-! Joint tracking of a material interface and a labeled solid cloud.
The same prescribed ambient velocity moves both. The three-dimensional
specialization uses the coordinate maximum norm of Coupled.Vec. -/
noncomputable section
namespace Kasumi.EvolveMotion
open Set Metric Real
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I J : Type*} {a b t δ ε σ τ : ℝ} {K : ℝ≥0} {v : ℝ → E → E}
  {X : E → ℝ → E} {Y D : I → ℝ → E} {Z W : J → ℝ → E}

/-- Coverage and absence of spurious initial markers are separate obligations. -/
structure Samples (S : Set E) (Y : I → ℝ → E) (a δ : ℝ) : Prop where
  covers : ∀ p ∈ S, ∃ i, dist p (Y i a) ≤ δ
  near : ∀ i, ∃ p ∈ S, dist p (Y i a) ≤ δ

theorem sample_error {S : Set E} (hv : Spatial v K a b) (hx : Motion v a b X)
    (hc : Samples S Y a δ) (hy : ∀ i, Approx v a b (Y i) (D i) ε)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hs : t ∈ Icc a b) :
    hausdorffDist (slice X t '' S) (shape Y t) ≤ gronwallBound δ K ε (t-a) := by
  let F : S → ℝ → E := fun p => X p
  have hf : Covers F Y a δ := by
    intro p
    simpa only [F, hx.init] using hc.covers p p.property
  have hg : Covers Y F a δ := by
    intro i
    obtain ⟨p, hp, h⟩ := hc.near i
    exact ⟨⟨p, hp⟩, by simpa only [F, hx.init, dist_comm (Y i a) p] using h⟩
  rw [image_eq_range]
  exact shape_error hv (fun p : S => hx.track p) hy hf hg hδ hε hs

/-- The lower margin concerns the reconstructed particle and each reconstructed
marker. A strictly positive value rules out a collision between those samples. -/
theorem particle_gap {S : Set E} {p : E} {z d : ℝ → E}
    (hv : Spatial v K a b) (hx : Motion v a b X)
    (hc : Samples S Y a δ) (hy : ∀ i, Approx v a b (Y i) (D i) ε)
    (hp : dist p (z a) ≤ σ) (hz : Approx v a b z d τ)
    (hs : t ∈ Icc a b) (i : I) :
    infDist p S * exp (-(K * (t-a))) - gronwallBound δ K ε (t-a)
      - gronwallBound σ K τ (t-a) ≤ dist (z t) (Y i t) := by
  obtain ⟨q, hq, hqi⟩ := hc.near i
  have hi := error hv (hx.track q) (hy i) (by rw [hx.init]; exact hqi : dist (X q a) (Y i a) ≤ δ) hs
  have hj := error hv (hx.track p) hz (by rw [hx.init]; exact hp : dist (X p a) (z a) ≤ σ) hs
  have hd := separation hv (hx.track p) (hx.track q) hs
  rw [hx.init, hx.init] at hd
  have low := ((mul_le_mul_of_nonneg_right (infDist_le_dist_of_mem (x := p) hq)
    (exp_nonneg _)).trans hd).trans (dist_triangle4_right _ _ (z t) (Y i t))
  linarith only [low, hi, hj]

/-- A single time slice, simultaneously for every marker and particle. -/
structure MaterialBounds (A : Set E) (P : J → E) (Y : I → ℝ → E) (Z : J → ℝ → E)
    (δ ε σ τ : ℝ) (K : ℝ≥0) (a t : ℝ) (g : E → E) : Prop where
  boundary : g '' frontier A = frontier (g '' A)
  interface : hausdorffDist (frontier (g '' A)) (shape Y t) ≤ gronwallBound δ K ε (t-a)
  particles : ∀ j, dist (g (P j)) (Z j t) ≤ gronwallBound σ K τ (t-a)
  gap : ∀ i j, infDist (P j) (frontier A) * exp (-(K * (t-a)))
    - gronwallBound δ K ε (t-a) - gronwallBound σ K τ (t-a) ≤ dist (Z j t) (Y i t)

theorem material_bounds [CompleteSpace E] {A : Set E} {P : J → E}
    (hv : Spatial v K a b) (ht : Temporal v a b) (hx : Motion v a b X)
    (hc : Samples (frontier A) Y a δ) (hy : ∀ i, Approx v a b (Y i) (D i) ε)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hp : ∀ j, dist (P j) (Z j a) ≤ σ) (hz : ∀ j, Approx v a b (Z j) (W j) τ)
    (hs : t ∈ Icc a b) :
    MaterialBounds A P Y Z δ ε σ τ K a t (slice X t) := by
  have he := transport_frontier hv ht hx hs A
  refine ⟨he, ?_, ?_, fun i j => particle_gap hv hx hc hy (hp j) (hz j) hs i⟩
  · rw [← he]
    exact sample_error hv hx hc hy hδ hε hs
  intro j
  exact error hv (hx.track (P j)) (hz j) (by rw [hx.init]; exact hp j) hs

open Coupled (Vec)

/-- This is an existence and error result for material motion once the
ambient velocity is given. There is no constitutive equation for v here. -/
theorem material_3d {A : Set Vec} {P : J → Vec} {v : ℝ → Vec → Vec}
    {Y D : I → ℝ → Vec} {Z W : J → ℝ → Vec}
    (hab : a ≤ b) (hv : Spatial v K a b) (ht : Temporal v a b)
    (hc : Samples (frontier A) Y a δ) (hy : ∀ i, Approx v a b (Y i) (D i) ε)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hp : ∀ j, dist (P j) (Z j a) ≤ σ) (hz : ∀ j, Approx v a b (Z j) (W j) τ) :
    ∃ X, Motion v a b X ∧ ContinuousOn (Function.uncurry X) (univ ×ˢ Icc a b) ∧
      ∀ t ∈ Icc a b, MaterialBounds A P Y Z δ ε σ τ K a t (slice X t) := by
  obtain ⟨X, hx⟩ := exists_motion hab hv ht
  exact ⟨X, hx, joint_continuous hv hx,
    fun _ hs => material_bounds hv ht hx hc hy hδ hε hp hz hs⟩

end Kasumi.EvolveMotion
#print axioms Kasumi.EvolveMotion.sample_error
#print axioms Kasumi.EvolveMotion.particle_gap
#print axioms Kasumi.EvolveMotion.material_bounds
#print axioms Kasumi.EvolveMotion.material_3d
