import PositiveWindow
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Field.Subfield.Basic

/-!
A field test for positive Laurent sums. The same argument treats all finite
supports, including gaps. It first recovers every power along a reachable
shift, then specializes to the presence of a linear term.
-/

namespace Kasumi.Positive

variable {K : Subfield ℝ} {x : ℝ} {s t : Finset ℕ} {A B : ℕ → ℝ}

/-- A real number belongs to K if every K-linear map killing 1 also kills it. -/
theorem mem_of_linear_test (K : Subfield ℝ) {y : ℝ}
    (test : ∀ f : ℝ →ₗ[K] ℝ, f 1 = 0 → f y = 0) : y ∈ K := by
  by_contra hy
  let U := Submodule.span K ({1} : Set ℝ)
  have hU : y ∉ U := by
    intro hyU
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hyU
    rw [Algebra.smul_def, mul_one] at ha
    exact hy (ha ▸ a.property)
  obtain ⟨g, gy, gU⟩ := Submodule.exists_dual_map_eq_bot_of_nmem hU (by infer_instance)
  have hone : (1 : ℝ) ∈ U := Submodule.subset_span (Set.mem_singleton 1)
  have hg : g 1 ∈ U.map g := Submodule.mem_map_of_mem hone
  rw [gU, Submodule.mem_bot] at hg
  have hgy := test ((Algebra.linearMap K ℝ).comp g) (by simp [hg])
  exact gy (Subtype.ext hgy)

/-- Multiplication by a scalar in the subfield commutes with the test map. -/
theorem linear_test_mul (f : ℝ →ₗ[K] ℝ) {a : ℝ} (ha : a ∈ K) (y : ℝ) :
    f (a * y) = a * f y := by
  exact map_smul f (⟨a, ha⟩ : K) y

/-- Normalization by the actual positive power, with no topological assumption on f. -/
noncomputable def profile (f : ℝ →ₗ[K] ℝ) (x : ℝ) (i : ℤ) : ℝ :=
  f (x ^ i) / x ^ i

/-- A single summand in the mean law. -/
theorem weighted_profile (f : ℝ →ₗ[K] ℝ) (hx : 0 < x)
    {a : ℝ} (ha : a ∈ K) (i d : ℤ) :
    a * x ^ d * profile f x (i + d) * x ^ i = f (a * x ^ d * x ^ i) := by
  calc
    _ = a * (x ^ (i + d) * profile f x (i + d)) := by
      rw [zpow_add₀ hx.ne']
      ring
    _ = a * f (x ^ (i + d)) := by
      unfold profile
      rw [mul_div_cancel₀ _ (zpow_ne_zero _ hx.ne')]
    _ = _ := by rw [mul_assoc, mul_comm (x ^ d), ← zpow_add₀ hx.ne', linear_test_mul f ha]

/-- A weighted Laurent sum lying in K induces a mean law at every integer translate. -/
theorem mean_of_sum (f : ℝ →ₗ[K] ℝ) (hx : 0 < x) (step : ℕ → ℤ)
    (hA : ∀ j ∈ s, A j ∈ K) (ha : ∀ j ∈ s, 0 ≤ A j)
    (hp : ∃ j ∈ s, 0 < j ∧ 0 < A j)
    (hv : (∑ j ∈ s, A j * x ^ step j) ∈ K) :
    MeanLaw (profile f x) s (fun j => A j * x ^ step j) step := by
  refine ⟨fun j hj => mul_nonneg (ha j hj) (zpow_pos hx _).le, ?_, ?_⟩
  · obtain ⟨k, hk, hk0, hkp⟩ := hp
    exact ⟨k, hk, hk0, mul_pos hkp (zpow_pos hx _)⟩
  intro i
  apply mul_right_cancel₀ (zpow_ne_zero i hx.ne')
  rw [Finset.sum_mul]
  calc
    _ = ∑ j ∈ s, f (A j * x ^ step j * x ^ i) :=
      Finset.sum_congr rfl fun j hj => weighted_profile f hx (hA j hj) i (step j)
    _ = _ := by
      rw [← map_sum, ← Finset.sum_mul, linear_test_mul f hv, ← Finset.sum_mul, mul_assoc]
      unfold profile
      rw [div_mul_cancel₀ _ (zpow_ne_zero i hx.ne')]

/-- Multiplying coefficients by positive powers preserves the orbit of the profile. -/
theorem scaled_moves (hx : 0 < x) (s t : Finset ℕ) (A B : ℕ → ℝ) :
    moves s t (fun j => A j * x ^ (j : ℤ)) (fun j => B j * x ^ (-(j : ℤ))) =
      moves s t A B := by
  ext d
  simp only [moves, Set.mem_setOf_eq, mul_pos_iff_of_pos_right (zpow_pos hx _)]

/-- Two positive sums in K recover all powers along paths of active displacements. -/
theorem zpow_mem_of_sum (K : Subfield ℝ) (hx : 0 < x)
    (hA : ∀ j ∈ s, A j ∈ K) (hB : ∀ j ∈ t, B j ∈ K)
    (ha : ∀ j ∈ s, 0 ≤ A j) (hb : ∀ j ∈ t, 0 ≤ B j)
    (hp : ∃ j ∈ s, 0 < j ∧ 0 < A j) (hq : ∃ j ∈ t, 0 < j ∧ 0 < B j)
    (hP : (∑ j ∈ s, A j * x ^ j) ∈ K) (hQ : (∑ j ∈ t, B j * x⁻¹ ^ j) ∈ K)
    {d : ℤ} (hd : d ∈ AddSubmonoid.closure (moves s t A B)) : x ^ d ∈ K := by
  apply mem_of_linear_test
  intro f h1
  have F := mean_of_sum f hx (fun j => j) hA ha hp (by simpa using hP)
  have R := mean_of_sum f hx (fun j => -(j : ℤ)) hB hb hq (by simpa using hQ)
  rw [← scaled_moves hx s t A B] at hd
  have hf := constant_on_orbit F R hd
  simpa [profile, h1, div_eq_zero_iff, zpow_ne_zero d hx.ne'] using hf

/-- The unit forward step recovers x itself, even when the reverse step has gaps. -/
theorem mem_of_sum (K : Subfield ℝ) (hx : 0 < x)
    (hA : ∀ j ∈ s, A j ∈ K) (hB : ∀ j ∈ t, B j ∈ K)
    (ha : ∀ j ∈ s, 0 ≤ A j) (hb : ∀ j ∈ t, 0 ≤ B j)
    (hs : 1 ∈ s) (hp : 0 < A 1) (hq : ∃ j ∈ t, 0 < j ∧ 0 < B j)
    (hP : (∑ j ∈ s, A j * x ^ j) ∈ K) (hQ : (∑ j ∈ t, B j * x⁻¹ ^ j) ∈ K) :
    x ∈ K := by
  have hu : (1 : ℤ) ∈ AddSubmonoid.closure (moves s t A B) :=
    AddSubmonoid.subset_closure (Or.inl ⟨1, hs, hp, rfl⟩)
  simpa using zpow_mem_of_sum K hx hA hB ha hb ⟨1, hs, Nat.one_pos, hp⟩ hq hP hQ hu

end Kasumi.Positive
#print axioms Kasumi.Positive.mem_of_linear_test
#print axioms Kasumi.Positive.linear_test_mul
#print axioms Kasumi.Positive.weighted_profile
#print axioms Kasumi.Positive.mean_of_sum
#print axioms Kasumi.Positive.scaled_moves
#print axioms Kasumi.Positive.zpow_mem_of_sum
#print axioms Kasumi.Positive.mem_of_sum
