import BuriedThreshold
import StationaryTrain
import StationaryMultiplier

/-! Attainment and an interior-support bound for the reciprocal-pressure extremum. The proof includes singular constrained optima and zero objective multiplier. -/
noncomputable section
namespace Kasumi.Buried

open Stationary

/-- Every optimizer has at most K different pressures in the open interval.
    This statement requires no strict inequalities between adjacent entries. -/
theorem stationary_bound (a : Range) (N K : ℕ) (hK : 0 < K) (S T : Train a)
    (hs : S.points.length = N) (ht : T.points.length = N) (hm : Matches K S T)
    (hmax : ∀ A B : Train a, A.points.length = N → B.points.length = N → Matches K A B →
      testSum A.points invPressure - testSum B.points invPressure ≤
        testSum S.points invPressure - testSum T.points invPressure) :
    ∃ U : Finset ℝ, U.card ≤ K ∧ ∀ p ∈ S.points ++ T.points,
      p ∈ Set.Ioo a.lo a.hi → p ∈ U := by
  obtain ⟨x,hx,hy⟩ := as_coordinates S T hs ht
  have hp := (feasible_iff x S T hx hy).mpr hm
  have hv : IsMaxOn (weighted signs invPressure) (feasible a signs K) x := by
    intro y hq
    change weighted signs invPressure y ≤ weighted signs invPressure x
    rw [signed_sum,signed_sum,hx,hy]
    exact hmax (from_row y hq true) (from_row y hq false) (count_row y true)
      (count_row y false) ((feasible_iff y _ _ rfl rfl).mp hq)
  obtain ⟨U,hU,he⟩ := interior_bound a signs x hK all_signs hp hv
  refine ⟨U,hU,?_⟩
  intro p hh h
  rw [←hx,←hy,joint_mem] at hh
  obtain ⟨j,rfl⟩ := hh
  exact he j h

theorem stationary_order (a : Range) (N K : ℕ) (hK : 0 < K) :
    ∃ S T : Train a, S.points.length = N ∧ T.points.length = N ∧ Matches K S T ∧
      (∀ A B : Train a, A.points.length = N → B.points.length = N → Matches K A B →
        testSum A.points invPressure - testSum B.points invPressure ≤
          testSum S.points invPressure - testSum T.points invPressure) ∧
      (∃ U : Finset ℝ, U.card ≤ K ∧ ∀ p ∈ S.points ++ T.points,
        p ∈ Set.Ioo a.lo a.hi → p ∈ U) := by
  obtain ⟨x,hx,hmax⟩ := exists_maximum a signs K (nonempty_pairs a N K)
  let S := from_row x hx true
  let T := from_row x hx false
  have hs : S.points.length = N := count_row x true
  have ht : T.points.length = N := count_row x false
  have hm : Matches K S T := (feasible_iff x S T rfl rfl).mp hx
  have hv (A B : Train a) (hA : A.points.length = N) (hB : B.points.length = N)
      (he : Matches K A B) :
      testSum A.points invPressure - testSum B.points invPressure ≤
        testSum S.points invPressure - testSum T.points invPressure := by
    obtain ⟨y,ha,hb⟩ := as_coordinates A B hA hB
    have hy : weighted signs invPressure y ≤ weighted signs invPressure x := hmax ((feasible_iff y A B ha hb).mpr he)
    rw [signed_sum,signed_sum,ha,hb] at hy
    exact hy
  exact ⟨S,T,hs,ht,hm,hv,stationary_bound a N K hK S T hs ht hm hv⟩

theorem stationary_max (a : Range) (N : ℕ) (hN : 2 ≤ N) :
    ∃ S T : Train a, S.points.length = N ∧ T.points.length = N ∧ Matches (N-1) S T ∧
      (∀ A B : Train a, A.points.length = N → B.points.length = N → Matches (N-1) A B →
        testSum A.points invPressure - testSum B.points invPressure ≤
          testSum S.points invPressure - testSum T.points invPressure) ∧
      (∃ U : Finset ℝ, U.card ≤ (N-1) ∧ ∀ p ∈ S.points ++ T.points,
        p ∈ Set.Ioo a.lo a.hi → p ∈ U) :=
  stationary_order a N (N-1) (by omega)

end Kasumi.Buried
#print axioms Kasumi.Buried.stationary_bound
#print axioms Kasumi.Buried.stationary_order
#print axioms Kasumi.Buried.stationary_max
