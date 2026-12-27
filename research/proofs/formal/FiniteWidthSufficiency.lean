import FiniteWidthSlots
import FiniteWidthLocal

/-! The full local modulus bound now follows from one fixed step. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

theorem field_leader (hn : 1≤n) (hr : 0<r) : (field n r).coeff n≠0 := by
  rw [field_top hn,sign]
  exact mul_ne_zero (mul_ne_zero (by positivity) (by positivity)) (by positivity)

theorem field_apart (hn : 1≤n) (hr : 0<r) (h : Active n r) :
    Apart (potential n r) (edge r) := by
  obtain ⟨f,hf,hs⟩ := field_slots hr h
  have ht := field_leader hn hr
  intro x y _ hxy _ hx hy
  rcases hx with rfl|hx
  · rcases hy with rfl|hy
    · rw [sub_zero,edge]
      exact le_add_of_nonneg_left (by positivity)
    obtain ⟨j,hj,rfl⟩ := no_others hf ht hy
    linarith only [(node_inside hn hr hj.le).1,(hs j hj).1]
  obtain ⟨i,hi,rfl⟩ := no_others hf ht hx
  rcases hy with rfl|hy
  · unfold edge
    linarith only [(node_inside hn hr (show i+1≤n from hi)).2,(hs i hi).2]
  obtain ⟨j,hj,rfl⟩ := no_others hf ht hy
  have hij : i<j := by
    by_contra! hh
    rcases hh.eq_or_lt with he|he
    · subst i;exact (lt_irrefl _ hxy)
    exact (not_lt_of_ge (hf.2.1 j i he hi).le) hxy
  linarith only [(hs i hi).2,node_le hr hij hj.le,(hs j hj).1]

theorem whole_step (hr : 0<r) (n : ℕ) : Whole (potential n r) (edge r) := by
  intro x hx hy
  rw [←value_jump,equation]
  exact target_range hr ⟨hx,le_of_add_le_add_right hy⟩ n

theorem sufficient (hn : 1≤n) (hr : 0<r) (h : Active n r) :
    Budget (potential n r) (edge r) 1 1 :=
  test_all (whole_step hr n) (field_apart hn hr h)

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.field_leader
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.field_apart
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.whole_step
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.sufficient
