import SimplexRefinement

/-! Add outlet faces on the same integer grid, intersect valid
partitions and check final outward conversions by cross-products.
The inequalities do not rely on a particular floating-point format. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

structure Enclosed (a b D : ℤ) (x : ℝ) : Prop where
  positive : 0 < (D:ℝ)
  lower : (a:ℝ) ≤ x * (D:ℝ)
  upper : x * (D:ℝ) ≤ (b:ℝ)

variable {a b c e D : ℤ} {x : ℝ}

theorem enclosed_bounds (h : Enclosed a b D x) :
    (a:ℝ) / D ≤ x ∧ x ≤ (b:ℝ) / D :=
  ⟨(div_le_iff₀ h.positive).mpr h.lower,(le_div_iff₀ h.positive).mpr h.upper⟩

theorem enclosed_order (h : Enclosed a b D x) : a ≤ b := by
  exact_mod_cast h.lower.trans h.upper

theorem intersect_enclosed (h : Enclosed a b D x) (h' : Enclosed c e D x) :
    Enclosed (max a c) (min b e) D x := by
  refine ⟨h.positive,?_,?_⟩
  · rw [Int.cast_max]
    exact max_le h.lower h'.lower
  · rw [Int.cast_min]
    exact le_min h.upper h'.upper

theorem sum_enclosed {F : Type} (s : Finset F) (hs : s.Nonempty)
    (a b : F → ℤ) (q : F → ℝ) (h : ∀ f ∈ s, Enclosed (a f) (b f) D (q f)) :
    Enclosed (∑ f ∈ s, a f) (∑ f ∈ s, b f) D (∑ f ∈ s, q f) := by
  obtain ⟨j,hj⟩ := hs
  refine ⟨(h j hj).positive,?_,?_⟩
  · rw [Int.cast_sum,sum_mul]
    exact sum_le_sum fun f hf => (h f hf).lower
  · rw [Int.cast_sum,sum_mul]
    exact sum_le_sum fun f hf => (h f hf).upper

theorem outward_checked (h : Enclosed a b D x) {m n p q : ℤ} (hn : 0 < n)
    (hq : 0 < q) (hl : m*D ≤ a*n) (hu : b*q ≤ p*D) :
    (m:ℝ)/n ≤ x ∧ x ≤ (p:ℝ)/q := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  apply And.intro
  · apply le_trans _ (enclosed_bounds h).1
    apply (div_le_div_iff₀ hn' h.positive).mpr
    exact_mod_cast hl
  · apply le_trans (enclosed_bounds h).2
    apply (div_le_div_iff₀ h.positive hq').mpr
    exact_mod_cast hu

def outletDen (d n g z B : ℕ) : ℤ := z * (B:ℤ) * guardScale d n g

theorem enclose_face (d n g : ℕ) {z B : ℕ} (hz : 0 < (z:ℝ)) (hB : 0 < (B:ℝ))
    (h : (a:ℝ)/guardScale d n g ≤ (z:ℝ)*B*x ∧ (z:ℝ)*B*x ≤ (b:ℝ)/guardScale d n g) :
    Enclosed a b (outletDen d n g z B) x := by
  have hs := guard_positive d n g
  have hD : (outletDen d n g z B : ℝ) = (z:ℝ)*B*(guardScale d n g : ℝ) := by
    simp only [outletDen,Int.cast_mul,Int.cast_natCast]
  refine ⟨?_,?_,?_⟩
  · rw [hD]
    exact mul_pos (mul_pos hz hB) hs
  · rw [hD,← mul_assoc,mul_comm x]
    exact (div_le_iff₀ hs).mp h.1
  · rw [hD,← mul_assoc,mul_comm x]
    exact (le_div_iff₀ hs).mp h.2

end Kasumi.Simplex

#print axioms Kasumi.Simplex.enclosed_bounds
#print axioms Kasumi.Simplex.enclosed_order
#print axioms Kasumi.Simplex.intersect_enclosed
#print axioms Kasumi.Simplex.sum_enclosed
#print axioms Kasumi.Simplex.outward_checked
#print axioms Kasumi.Simplex.enclose_face
