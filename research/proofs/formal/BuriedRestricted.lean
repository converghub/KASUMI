import BuriedBounded

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

open Stationary Filter Topology Extremal
variable (a : Range) (N : ℕ) (M : ℝ)

def restricted :=
  feasible a (signs (N:=N)) (N-1) ∩ {x | |weighted signs (fun p => p^N) x| ≤ M}

theorem compact_restricted : IsCompact (restricted a N M) := by
  apply (compact_domain _ _ _).inter_right
  apply isClosed_le _ continuous_const
  unfold weighted
  exact (continuous_finset_sum _ fun j _ =>
    continuous_const.mul ((continuous_apply j).pow _)).abs

theorem last_defect (x : Coords N) (hx : x ∈ feasible a signs (N-1)) :
    lastGap N (from_row x hx true) (from_row x hx false) =
      weighted signs (fun p => p^N) x := by
  rw [signed_sum]
  rfl

variable {a N M} (x : Coords N) (hx : x ∈ restricted a N M)
  (hN : 0 < N) (hmax : IsMaxOn (weighted signs invPressure) (restricted a N M) x)

include hx hN
theorem restricted_move (y : Coords N) (hy : ∀ j, Admits a (y j))
    (he : ∀ k : Fin N, constraint signs k y = constraint signs k x) :
    y ∈ restricted a N M := by
  refine ⟨⟨hy,fun k => ?_⟩,?_⟩
  · exact (he ⟨k.val,by omega⟩).trans (hx.1.2 k)
  have hv := he ⟨N-1,by omega⟩
  unfold constraint at hv
  simp only [Nat.sub_add_cancel hN] at hv
  change |weighted signs (fun p => p^N) y| ≤ M
  rw [hv]
  exact hx.2

include hmax
theorem local_restricted :
    IsLocalExtrOn (weighted signs invPressure ∘ keep a x)
      {y | ∀ k : Fin N, (constraint signs k ∘ keep a x) y =
        (constraint signs k ∘ keep a x) x} x := by
  apply Or.inr
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [nearby a x hx.1.1] with y hy he
  simp only [Set.mem_setOf_eq,Function.comp_apply,Stationary.fix] at he ⊢
  exact hmax (restricted_move x hx hN (keep a x y) hy he)

theorem restricted_support :
    ∃ U : Finset ℝ, U.card ≤ N ∧ ∀ i, x i ∈ Ioo a.lo a.hi → x i ∈ U := by
  classical
  obtain ⟨c,v,hcv,he⟩ :=
    (local_restricted x hx hN hmax).exists_multipliers_of_hasStrictFDerivAt
      (constraint_strict a signs x) (objective_strict a signs x hx.1.1)
  let R := Finset.univ.filter (fun i => x i ∈ Ioo a.lo a.hi)
  refine ⟨R.image x,pressure_count c v _ hN hcv ?_,?_⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨by linarith only [positive (hx.1.1 i)],
      at_interior a signs x he i (Finset.mem_filter.mp hi).2 (all_signs i)⟩
  intro i hi
  exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩,rfl⟩

end Kasumi.Buried
#print axioms Kasumi.Buried.compact_restricted
#print axioms Kasumi.Buried.last_defect
#print axioms Kasumi.Buried.restricted_move
#print axioms Kasumi.Buried.local_restricted
#print axioms Kasumi.Buried.restricted_support
