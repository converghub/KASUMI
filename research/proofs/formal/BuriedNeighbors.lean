import BuriedCritical

noncomputable section
namespace Kasumi.Buried.Extremal
open Polynomial Finset Set
open scoped Polynomial
variable {N : ℕ} {xs ys : List ℝ} {R : Finset ℝ} {l u : ℝ}
variable (h : Tight N l u xs ys R)
include h

theorem interior {z : ℝ} (hz : z ∈ R) (ha : l < z) (hb : z < u) :
    eval z (derivative (prodP xs)) = 0 := by
  obtain ⟨v,hv,hlo⟩ := Finset.exists_max_image (R.filter (· < z)) id
    ⟨l,mem_filter.mpr ⟨h.left,ha⟩⟩
  obtain ⟨w,hw,hhi⟩ := Finset.exists_min_image (R.filter (z < ·)) id
    ⟨u,mem_filter.mpr ⟨h.right,hb⟩⟩
  obtain ⟨hv,h₁⟩ := mem_filter.mp hv
  obtain ⟨hw,h₂⟩ := mem_filter.mp hw
  obtain ⟨x,hx,hR,he⟩ := three_levels h hv hw hz h₁ h₂
  rcases lt_trichotomy x z with h'|h'|h'
  · exact (not_le_of_gt hx.1 (hlo _ (mem_filter.mpr ⟨hR,h'⟩))).elim
  · exact h' ▸ he
  exact (not_le_of_gt hx.2 (hhi _ (mem_filter.mpr ⟨hR,h'⟩))).elim

def quadratic (l u : ℝ) : ℝ[X] := (X-C l)*(X-C u)

theorem identity_roots :
    radical R ∣ quadratic l u * derivative (prodP xs) := by
  unfold radical
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hij
    exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hij).isUnit
  intro i hi
  rw [dvd_iff_isRoot]
  change eval i _ = 0
  rw [eval_mul,quadratic,eval_mul,eval_sub,eval_sub,eval_X,eval_C,eval_C]
  obtain ⟨hl,hu⟩ := h.containsAll _ hi
  rcases hl.eq_or_lt with h1|h1
  · simp [h1]
  rcases hu.eq_or_lt with h2|h2
  · simp [h2]
  rw [interior h hi h1 h2,mul_zero]

omit h in
theorem quadratic_degree (l u : ℝ) : (quadratic l u).natDegree = 2 := by
  rw [quadratic,natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
    natDegree_X_sub_C,natDegree_X_sub_C]

end Kasumi.Buried.Extremal
#print axioms Kasumi.Buried.Extremal.interior
#print axioms Kasumi.Buried.Extremal.identity_roots
#print axioms Kasumi.Buried.Extremal.quadratic_degree
