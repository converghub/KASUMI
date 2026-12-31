import EvolveGain
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! From a residual evaluation and derivative rows to field enclosures.
The residual space may include initial, boundary and interface equations. -/
noncomputable section
namespace Kasumi.Evolve
open Finset Function Metric Set

variable {I : Type*} [Fintype I]
  {E : I → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [Fintype I] in
theorem tube_convex (c : ∀ i, E i) (r : I → ℝ) : Convex ℝ (tube c r) := by
  intro x hx y hy a b ha hb hab i
  exact convex_closedBall (c i) (r i) (x := x i) (hx i) (y := y i) (hy i) ha hb hab

def correct (R : (∀ i, E i) → Y) (B : Y →L[ℝ] (∀ i, E i)) (x : ∀ i, E i) :=
  x - B (R x)

variable {R : (∀ i, E i) → Y} {B : Y →L[ℝ] (∀ i, E i)}
  {D : Set (∀ i, E i)} {A : I → I → ℝ}

omit [Fintype I] in
theorem correction_defect (x : ∀ i, E i) (i : I) :
    dist (correct R B x i) (x i) = ‖B (R x) i‖ := by
  simp [dist_eq_norm, correct, sub_right_comm (x i) _ (x i)]

omit [Fintype I] in
theorem no_hidden_residual (faithful : ∀ x ∈ D, B (R x) = 0 → R x = 0)
    {x : ∀ i, E i} (hx : x ∈ D) : correct R B x = x ↔ R x = 0 := by
  simp only [correct, sub_eq_self]
  exact ⟨faithful x hx, fun h => by rw [h, map_zero]⟩

theorem influence_of_derivative (cv : Convex ℝ D)
    {J : (∀ i, E i) → (∀ i, E i) →L[ℝ] Y}
    (hd : ∀ x ∈ D, HasFDerivWithinAt R (J x) D x)
    (rows : ∀ x ∈ D, ∀ v : (∀ i, E i), ∀ i,
      ‖v i - B (J x v) i‖ ≤ step A (fun j => ‖v j‖) i) :
    Influence (correct R B) D A := by
  intro x hx y hy i
  let g := (AffineMap.lineMap y x : ℝ → (∀ i, E i))
  have seg : MapsTo g (Icc 0 1) D := cv.mapsTo_lineMap hy hx
  have d : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt ((fun z => correct R B z i) ∘ g)
        ((x - y) i - B (J (g t) (x - y)) i) (Icc 0 1) t := by
    intro t ht
    have jp := (hd (g t) (seg ht)).comp_hasDerivWithinAt t
      (show HasDerivWithinAt g (x-y) (Icc 0 1) t from AffineMap.hasDerivWithinAt_lineMap) seg
    have p := (B.hasFDerivAt.comp_hasDerivWithinAt t jp)
    have s := (show HasDerivWithinAt g (x-y) (Icc 0 1) t from
      AffineMap.hasDerivWithinAt_lineMap).sub p
    exact (ContinuousLinearMap.proj i).hasFDerivAt.comp_hasDerivWithinAt t s
  have b (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :=
    rows (g t) (seg (Ico_subset_Icc_self ht)) (x-y) i
  simpa [g, dist_eq_norm] using norm_image_sub_le_of_norm_deriv_le_segment_01' d b

variable [∀ i, CompleteSpace (E i)]

/-- The defect is evaluated only at c. Derivative control and exclusion
of invisible residuals hold throughout the product of closed balls. -/
theorem validate {c : ∀ i, E i} {r : I → ℝ} (hr : ∀ i, 0 ≤ r i)
    (ha : ∀ i j, 0 ≤ A i j)
    (faithful : ∀ x ∈ tube c r, B (R x) = 0 → R x = 0)
    {J : (∀ i, E i) → (∀ i, E i) →L[ℝ] Y}
    (hd : ∀ x ∈ tube c r, HasFDerivWithinAt R (J x) (tube c r) x)
    (rows : ∀ x ∈ tube c r, ∀ v : (∀ i, E i), ∀ i,
      ‖v i - B (J x v) i‖ ≤ step A (fun j => ‖v j‖) i)
    (hdef : ∀ i, ‖B (R c) i‖ + step A r i ≤ r i)
    {n : ℕ} {k : ℝ} (hk0 : 0 ≤ k) (hk : k < 1) (hg : ∀ i, gain A n i ≤ k) :
    ∃ u ∈ tube c r, R u = 0 ∧ (∀ v ∈ tube c r, R v = 0 → v = u) ∧
      ∀ z ∈ tube c r, ∀ b : I → ℝ, (∀ i, ‖B (R z) i‖ + step A b i ≤ b i) →
        u ∈ tube z b := by
  have ht := influence_of_derivative (tube_convex c r) hd rows
  obtain ⟨u,⟨hu,hf⟩,unique⟩ := existence_box ha hr ht
    (fun i => by rw [correction_defect]; exact hdef i) hk0 hk hg
  refine ⟨u, hu, (no_hidden_residual faithful hu).mp hf, ?_, ?_⟩
  · exact fun v hv h => unique v ⟨hv,(no_hidden_residual faithful hv).mpr h⟩
  · intro z hz b hb
    exact posterior ha ht hk hg hu hf z hz b (fun i => by rw [correction_defect]; exact hb i)

omit [Fintype I] in
/-- The domains may differ by block. The discrete topology permits
bounded fields with jumps. No mesh or finite sample set is required. -/
theorem all_points {Ω : I → Type*} [∀ i, TopologicalSpace (Ω i)]
    {V : I → Type*} [∀ i, MetricSpace (V i)]
    {u z : ∀ i, BoundedContinuousFunction (Ω i) (V i)} {b : I → ℝ}
    (hb : ∀ i, 0 ≤ b i) :
    u ∈ tube z b ↔ ∀ i, ∀ x : Ω i, dist (u i x) (z i x) ≤ b i :=
  forall_congr' fun i => BoundedContinuousFunction.dist_le (hb i)

end Kasumi.Evolve
#print axioms Kasumi.Evolve.tube_convex
#print axioms Kasumi.Evolve.correction_defect
#print axioms Kasumi.Evolve.no_hidden_residual
#print axioms Kasumi.Evolve.influence_of_derivative
#print axioms Kasumi.Evolve.validate
#print axioms Kasumi.Evolve.all_points
