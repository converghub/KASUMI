import MomentOriented

/-! Any extremum of an oriented signed sum occurs either on the diagonal or on the two cosine rows. -/
noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable (ha : a.lo < a.hi) (hN : 2≤N) (hd : Chain a N D) (hc : Cap a D N 0)

include ha hN hd hc
theorem boundary_values {x : Coords N} (hx : x ∈ orderedSet a N)
    (he : IsMinOn (weighted signs (D 0)) (orderedSet a N) x ∨
          IsMaxOn (weighted signs (D 0)) (orderedSet a N) x) :
    weighted signs (D 0) x=0 ∨ weighted signs (D 0) x=extremum a N D := by
  let S := from_row x hx.1 true
  let T := from_row x hx.1 false
  have hp : Pair N S T := as_pair x hx.1
  obtain ⟨ht,hl⟩ := signed_level (u:=x) rfl rfl hN hp
  rw [objective_read (u:=x) (S:=S) (T:=T) rfl rfl]
  rcases (hl.mp hx.2).eq_or_lt with h|h
  · exact .inl (diff_of_zero hN hp h.symm)
  exact .inr (ring_objective ha hN hp h (optimal_ordered hN hd hc x hx (ht.mpr h) he))

theorem trapped (hp : Pair N S T) (hs : inverse T ≤ inverse S) :
    diff D S T ∈ Icc (min 0 (extremum a N D)) (max 0 (extremum a N D)) := by
  obtain ⟨x,h₁,h₂⟩ := as_coordinates S T hp.left hp.right
  have hx := ordered_mem h₁ h₂ hN hp hs
  have hv : ContinuousOn (weighted signs (D 0)) (orderedSet a N) :=
    (regular hN hd).mono fun _ hy => hy.1
  obtain ⟨u,hu,hmin⟩ := (compact_ordered a N).exists_isMinOn ⟨x,hx⟩ hv
  obtain ⟨v,hw,hmax⟩ := (compact_ordered a N).exists_isMaxOn ⟨x,hx⟩ hv
  rw [←objective_read h₁ h₂]
  constructor
  · refine le_trans ?_ (hmin hx)
    rcases boundary_values ha hN hd hc hu (.inl hmin) with h|h <;> rw [h]
    · exact min_le_left _ _
    exact min_le_right _ _
  refine le_trans (hmax hx) ?_
  rcases boundary_values ha hN hd hc hw (.inr hmax) with h|h <;> rw [h]
  · exact le_max_left _ _
  exact le_max_right _ _

theorem all_zero (h : extremum a N D=0) (x : Coords N) (hx : x ∈ orderedSet a N) :
    weighted signs (D 0) x=0 := by
  have hp := as_pair x hx.1
  have hz := trapped ha hN hd hc hp ((signed_level (u:=x) rfl rfl hN hp).2.mp hx.2)
  rw [h,min_self,max_self,Set.mem_Icc] at hz
  exact (objective_read (u:=x) (S:=from_row x hx.1 true)
    (T:=from_row x hx.1 false) rfl rfl D).trans (hz.2.antisymm hz.1)

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.boundary_values
#print axioms Kasumi.Buried.Moment.trapped
#print axioms Kasumi.Buried.Moment.all_zero
