import FiniteWidthReflection
import FiniteWidthActive

/-! There is one and only one critical point between successive saturated unit intervals. At the threshold the first or last gap may include a stationary endpoint. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

theorem boundary_root (hn : 1≤n) (hr : 0<r) (h : Active n r) :
    ∃ z∈Icc 1 (node n r 1), (field n r).eval z=0 := by
  have hc := active_clear h hn hr
  have ht := h.2.2
  rw [←endpoint] at ht
  rcases hn.eq_or_lt with he|he
  · subst n
    have hz := field_flip hr 1 (1/r)
    rw [edge,show 1/r+1-1/r=1 by ring,sign,pow_one,neg_one_mul] at hz
    have hu : (field 1 r).eval (node 1 r 1)≤0 := by
      rw [node_last le_rfl,hz];exact neg_nonpos.mpr ht
    exact intermediate_value_Icc' (clear_left hr hc) (field 1 r).continuousOn
      (show (0:ℝ)∈Icc ((field 1 r).eval (node 1 r 1)) ((field 1 r).eval 1) from ⟨hu,ht⟩)
  obtain ⟨z,hz,hu⟩ := inside_hole hn hr 0
  have hy := hz.2.trans (right_cross hr h.2.1 (show 0+1<n from he))
  refine ⟨z,⟨?_,hy.le⟩,hu⟩
  by_contra! hh
  have hs := left_decreasing hn hr hc hh (clear_left hr hc)
  exact (not_le_of_gt hs) (hu.trans_le ht)

theorem slot (hi : i<n) (hr : 0<r) (h : Active n r) :
    ∃ z∈Icc (node n r i+1) (node n r (i+1)), (field n r).eval z=0 := by
  have hn : 1≤n := by omega
  by_cases h₀ : i=0
  · subst i
    rw [node_zero,zero_add]
    exact boundary_root hn hr h
  rcases (show i+1≤n from hi).eq_or_lt with he|he
  · obtain ⟨z,hz,hu⟩ := boundary_root hn hr h
    refine ⟨edge r-z,?_,?_⟩
    · rw [show i+1=n from he,node_last hn,show i=n-1 by omega,node_flip hn hn]
      unfold edge
      constructor <;> linarith only [hz.1,hz.2]
    rw [field_flip hr,sub_sub_cancel,hu,mul_zero]
  obtain ⟨z,hz,hu⟩ := inside_hole hn hr i
  exact ⟨z,⟨(left_cross hr h.2.1 (Nat.pos_of_ne_zero h₀) hi).le.trans hz.1.le,
    hz.2.le.trans (right_cross hr h.2.1 he).le⟩,hu⟩

theorem node_le (hr : 0<r) (h : i≤j) (hj : j≤n) : node n r i≤node n r j := by
  rcases h.eq_or_lt with he|he
  · rw [he]
  exact (node_inc hr he hj).le

theorem field_slots (hr : 0<r) (h : Active n r) :
    ∃ f, Split (field n r) n f ∧ ∀ i, i<n → f i∈Icc (node n r i+1) (node n r (i+1)) := by
  choose! f h₁ h₂ using fun i hi => slot (i:=i) hi hr h
  refine ⟨f,⟨field_width n r,?_,h₂⟩,h₁⟩
  intro i j hij hj
  have hu := (h₁ i (hij.trans hj)).2.trans (node_le hr hij hj.le)
  exact hu.trans_lt (lt_of_lt_of_le (lt_add_one _) (h₁ j hj).1)

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.boundary_root
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.slot
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.node_le
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.field_slots
