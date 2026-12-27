import MomentSegment

noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

theorem edge_bound {g : ℝ → ℝ} (hs : FiniteSlope a g) (k : ℕ) :
    ∃ c : ℝ, 0≤c ∧ ∀ x y : ℝ, a.lo<x → x≤y →
      g (atEdge a x)-g (atEdge a y)≤c*(pole k x-pole k y) := by
  obtain ⟨M,hM,hs⟩ := hs
  have ht := steep_pos k (a.strong.trans_le a.valid)
  let c := M / steep k a.hi
  have hc : 0≤c := div_nonneg hM ht.le
  have he : M=c*steep k a.hi := (div_mul_cancel₀ M ht.ne').symm
  refine ⟨c,hc,?_⟩
  intro x y hx hy
  have hu := a.strong.trans hx
  have hv := hu.trans_le hy
  rcases (edge_mono a hy).eq_or_lt with hz|hz
  · rw [hz,sub_self]
    exact mul_nonneg hc (sub_nonneg.mpr ((pole_decreasing k).antitoneOn hu hv hy))
  have hl : x<a.hi := by
    rw [atEdge,max_eq_right hx.le] at hz
    exact lt_of_not_ge (fun h => by
      rw [min_eq_left h] at hz
      exact (not_le_of_gt hz) (on_edge a y).2)
  have hw : atEdge a y ≤ y := by
    rw [atEdge,max_eq_right (hx.le.trans hy)]
    exact min_le_right _ _
  rw [edge_id (x:=x) ⟨hx.le,hl.le⟩] at hz ⊢
  have h₁ := hs _ _ hx.le hz (on_edge a y).2
  have h₂ := steep_le k hu hz (on_edge a y).2
  have h₃ := (pole_decreasing k).antitoneOn (hu.trans hz) hv hw
  rw [he,mul_assoc] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_left (h₂.trans (sub_le_sub_left h₃ _)) hc)

theorem continued_profile (hs : Profile a N D) (hl : FiniteSlope a (D (N-1))) :
    Shape a.lo N (extend a D N) := by
  constructor
  · exact fun _ hi z _ => global hs.toSmooth hi z
  · intro x _ y _ hx
    rw [top_ext,top_ext]
    exact hs.anti (on_edge a x) (on_edge a y) (edge_mono a hx)
  · intro x y z hx hy hz
    rw [top_ext,top_ext,top_ext]
    exact bent_edge hs.anti hs.bent hx hy hz
  obtain ⟨c,hc,he⟩ := edge_bound hl (N-1)
  refine ⟨c,hc,?_⟩
  intro x hx y _ hy
  simp only [join,top_ext]
  linarith only [he x y hx hy]

theorem same_reading (hs : Smooth a N D) (hn : 2≤N) (hb : a.lo ≤ b.lo) (he : b.hi ≤ a.hi)
    (Y : Train b) : testSum Y.points (extend a D N 0)=testSum Y.points (D 0) := by
  apply congrArg List.sum
  exact List.map_congr_left fun x hx =>
    original hs (by omega) ⟨hb.trans (Y.valid x hx).1,(Y.valid x hx).2.trans he⟩

theorem same_diff (hs : Smooth a N D) (hn : 2≤N) (hb : a.lo ≤ b.lo) (he : b.hi ≤ a.hi)
    (Y Z : Train b) : diff (extend a D N) Y Z = diff D Y Z := by
  rw [diff,diff,same_reading hs hn hb he,same_reading hs hn hb he]

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.edge_bound
#print axioms Kasumi.Buried.Moment.continued_profile
#print axioms Kasumi.Buried.Moment.same_reading
#print axioms Kasumi.Buried.Moment.same_diff
