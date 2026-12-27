import FiniteWidthGaps
import FiniteWidthMovement

/-! Separated node windows give stationary points in all the interior gaps. The boundary signs will account for the two end gaps. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

def clear (n : ℕ) (r : ℝ) := r≤gate n 1
def cap (n : ℕ) (r : ℝ) := (n:ℝ)^2*r≤4/3
def safe (n : ℕ) (r : ℝ) := (n:ℝ)^2*r≤1

theorem gap_clear (h : clear n r) (hr : 0<r) (hi : i<n) :
    node n r i+1≤node n r (i+1) := by
  rw [node,node,←le_sub_iff_add_le',←sub_div,one_le_div hr]
  exact h.trans (gap_first hi)

theorem spaced (h : clear n r) (hr : 0<r) (hij : i<j) (hj : j≤n) :
    node n r i+1≤node n r j := by
  have hh := gap_clear h hr (show i<n by omega)
  rcases (show i+1≤j from hij).eq_or_lt with he|he
  · rwa [←he]
  exact hh.trans (node_inc hr he hj).le

theorem cap_clear (hn : 2≤n) (h : cap n r) : clear n r := by
  unfold clear
  apply le_of_mul_le_mul_left _ (by positivity : 0<(n:ℝ)^2)
  exact le_trans h ((by norm_num : (4:ℝ)/3≤2).trans (gate_lower hn))

theorem safe_clear (hn : 1≤n) (h : safe n r) : clear n r := by
  rcases hn.eq_or_lt with he|he
  · subst n
    unfold clear
    rw [gate_last le_rfl]
    simpa [safe] using h
  exact cap_clear he (le_trans h (by norm_num : (1:ℝ)≤4/3))

theorem right_cross (hr : 0<r) (h : cap n r) (hi : i+1<n) :
    root n r i+1 < node n r (i+1) := by
  rw [root,node,←lt_sub_iff_add_lt',←sub_div,one_lt_div hr]
  apply lt_of_mul_lt_mul_left _ (by positivity : 0≤(n:ℝ)^2)
  exact lt_of_le_of_lt h (second_interval hi)

theorem left_cross (hr : 0<r) (h : cap n r) (h₀ : 0< i) (hi : i<n) :
    node n r i+1 < root n r i := by
  rw [root,node,←lt_sub_iff_add_lt',←sub_div,one_lt_div hr]
  apply lt_of_mul_lt_mul_left _ (by positivity : 0≤(n:ℝ)^2)
  exact lt_of_le_of_lt h (first_interval h₀ hi)

theorem inside_hole (hn : 1≤n) (hr : 0<r) (i : ℕ) :
    ∃ z∈Ioo (root n r i) (root n r i+1), (field n r).eval z=0 := by
  have h : (potential n r).eval (root n r i)=(potential n r).eval (root n r i+1) :=
    (sub_eq_zero.mp (by rw [←value_jump,equation,hole hn hr])).symm
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_zero (by linarith : root n r i<root n r i+1)
    (potential n r).continuousOn h
  exact ⟨z,hz,by rw [field,←Polynomial.deriv];exact he⟩

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.gap_clear
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.spaced
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.cap_clear
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.safe_clear
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.right_cross
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.left_cross
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.inside_hole
