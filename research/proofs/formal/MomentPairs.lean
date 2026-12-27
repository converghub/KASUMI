import MomentStationary

noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

structure Pair (N : ℕ) (S T : Train a) : Prop where
  left : S.points.length=N
  right : T.points.length=N
  matches' : Matches (N-1) S T

def diff (D : Jet) (S T : Train a) : ℝ := testSum S.points (D 0)-testSum T.points (D 0)

def extremum (a : Range) (N : ℕ) (D : Jet) := diff D (ringTrain a N 0) (ringTrain a N Real.pi)

theorem pair_ring (a : Range) (hn : 2≤N) :
    Pair N (ringTrain a N 0) (ringTrain a N Real.pi) :=
  ⟨ring_count ..,ring_count ..,ring_matches (by omega) _ _⟩

theorem swapped (h : Pair N S T) : Pair N T S :=
  ⟨h.right,h.left,fun i hi => (h.matches' i hi).symm⟩

theorem diff_of_zero (hN : 2≤N) (h : Pair N S T) (he : inverse S=inverse T) :
    diff D S T=0 := sub_eq_zero.mpr
  (tests_eq ((iff_prod (by omega) h.left h.right h.matches').mp he) _)

theorem diff_swap (D : Jet) (S T : Train a) : diff D T S= -diff D S T := by
  unfold diff
  ring

theorem ring_case (ha : a.lo < a.hi) (hN : 2≤N)
    (h : Pair N S T) (hs : inverse T < inverse S) (hu : small (N-1) S T) :
    prodP S.points=prodP (ringTrain a N 0).points ∧
    prodP T.points=prodP (ringTrain a N Real.pi).points :=
  equality ha hN h.left h.right h.matches'
    (finite_gap ha hN h.left h.right h.matches' hs hu)

theorem ring_objective (ha : a.lo < a.hi) (hN : 2≤N)
    (h : Pair N S T) (hs : inverse T < inverse S) (hu : small (N-1) S T) :
    diff D S T=extremum a N D := by
  obtain ⟨h₁,h₂⟩ := ring_case ha hN h hs hu
  rw [diff,extremum,diff,tests_eq h₁,tests_eq h₂]

theorem signed_equiv (hN : 2≤N) (h : Pair N S T) :
    (0<(-1:ℝ)^N*lastGap N S T ↔ inverse T < inverse S) ∧
    (0≤(-1:ℝ)^N*lastGap N S T ↔ inverse T ≤ inverse S) := by
  have hp := product_pos S
  have ht := inv_pos (S:=T) (by rw [h.right];omega)
  have hh : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have he : inverse T*((-1:ℝ)^N*lastGap N S T) =
      N*product S*(inverse S-inverse T) := by
    rw [←product_gap (by omega) h.left h.right h.matches']
    linear_combination -(N:ℝ)*same_penultimate (by omega) h.left h.right h.matches'
  constructor
  · rw [←mul_pos_iff_of_pos_left ht,he,mul_pos_iff_of_pos_left (mul_pos hh hp),sub_pos]
  rw [←mul_nonneg_iff_of_pos_left ht,he,mul_nonneg_iff_of_pos_left (mul_pos hh hp),sub_nonneg]

theorem as_pair (x : Coords N) (hx : x ∈ feasible a signs (N-1)) :
    Pair N (from_row x hx true) (from_row x hx false) :=
  ⟨count_row ..,count_row ..,(feasible_iff x _ _ rfl rfl).mp hx⟩

theorem regular (hN : 2≤N) (hD : Chain a N D) :
    ContinuousOn (weighted (signs (N:=N)) (D 0)) (feasible a signs (N-1)) := by
  unfold weighted
  refine continuousOn_finset_sum _ fun j _ => continuousOn_const.mul ?_
  intro x hx
  exact ((strict_zero hN hD _ (hx.1 j)).hasDerivAt.continuousAt.comp (f:=fun y : Coords N => y j)
    (continuous_apply j).continuousAt).continuousWithinAt

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.pair_ring
#print axioms Kasumi.Buried.Moment.swapped
#print axioms Kasumi.Buried.Moment.diff_of_zero
#print axioms Kasumi.Buried.Moment.diff_swap
#print axioms Kasumi.Buried.Moment.ring_case
#print axioms Kasumi.Buried.Moment.ring_objective
#print axioms Kasumi.Buried.Moment.signed_equiv
#print axioms Kasumi.Buried.Moment.as_pair
#print axioms Kasumi.Buried.Moment.regular
