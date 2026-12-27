import MomentPairs

/-! On the strictly oriented part of the compact feasible set, the orientation inequality is inactive. -/
noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

def level (x : Coords N) : ℝ := (-1:ℝ)^N * weighted signs (fun p => p^N) x

def orderedSet (a : Range) (N : ℕ) :=
  feasible a (signs (N:=N)) (N-1) ∩ {x | 0 ≤ level x}

theorem continuous_level (N : ℕ) : Continuous (level (N:=N)) := by
  unfold level weighted
  exact continuous_const.mul (continuous_finset_sum _ fun j _ =>
    continuous_const.mul ((continuous_apply j).pow _))

theorem compact_ordered (a : Range) (N : ℕ) : IsCompact (orderedSet a N) :=
  (compact_domain ..).inter_right (isClosed_le continuous_const (continuous_level _))

variable {u : Coords N} (hs : row u true=S.points) (ht : row u false=T.points)

include hs ht
theorem objective_read (D : Jet) : weighted signs (D 0) u = diff D S T := by
  rw [diff,signed_sum,hs,ht]

theorem signed_level (hN : 2≤N) (hp : Pair N S T) :
    (0<level u ↔ inverse T < inverse S) ∧ (0≤level u ↔ inverse T ≤ inverse S) := by
  rw [level,signed_sum,hs,ht]
  exact signed_equiv hN hp

theorem ordered_mem (hN : 2≤N) (hp : Pair N S T) (he : inverse T ≤ inverse S) :
    u ∈ orderedSet a N :=
  ⟨(feasible_iff u _ _ hs ht).mpr hp.matches',(signed_level hs ht hN hp).2.mpr he⟩

omit hs ht
theorem level_nearby (x : Coords N) (hx : x ∈ orderedSet a N) (hv : 0<level x) :
    ∀ᶠ y in 𝓝 x, 0<level (keep a x y) ∧ ∀ i, Admits a (keep a x y i) := by
  have h : ContinuousAt (level ∘ keep a x) x :=
    (continuous_level _).continuousAt.comp (continuousAt_pi.mpr fun i =>
      (keep_strict a x i).hasFDerivAt.continuousAt)
  have he : 0<(level ∘ keep a x) x := by rw [Function.comp_apply,Stationary.fix]; exact hv
  have hv' : ∀ᶠ y in 𝓝 x, 0 < level (keep a x y) := h (lt_mem_nhds he)
  exact hv'.and (nearby a x hx.1.1)

theorem interior_ordered (x : Coords N) (hx : x ∈ orderedSet a N) (hv : 0<level x) :
    ∀ᶠ y in 𝓝[{y | ∀ k : Fin (N-1), (constraint signs k ∘ keep a x) y =
      (constraint signs k ∘ keep a x) x}] x, keep a x y ∈ orderedSet a N := by
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [level_nearby x hx hv] with y hy he
  simp only [Set.mem_setOf_eq,Function.comp_apply,Stationary.fix] at he
  exact ⟨⟨hy.2,fun i => (he i).trans (hx.1.2 i)⟩,hy.1.le⟩

theorem optimal_ordered (hN : 2≤N) (hd : Chain a N D) (hc : Cap a D N 0)
    (x : Coords N) (hx : x ∈ orderedSet a N) (hv : 0<level x)
    (h : IsMinOn (weighted signs (D 0)) (orderedSet a N) x ∨
         IsMaxOn (weighted signs (D 0)) (orderedSet a N) x) :
    small (N-1) (from_row x hx.1 true) (from_row x hx.1 false) := by
  apply size hN rfl hd hc x hx.1.1 rfl rfl
  rcases h with h|h
  · apply Or.inl
    filter_upwards [interior_ordered x hx hv] with y hy
    simp only [Function.comp_apply,Stationary.fix]
    exact h hy
  apply Or.inr
  filter_upwards [interior_ordered x hx hv] with y hy
  simp only [Function.comp_apply,Stationary.fix]
  exact h hy

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.continuous_level
#print axioms Kasumi.Buried.Moment.compact_ordered
#print axioms Kasumi.Buried.Moment.objective_read
#print axioms Kasumi.Buried.Moment.signed_level
#print axioms Kasumi.Buried.Moment.ordered_mem
#print axioms Kasumi.Buried.Moment.level_nearby
#print axioms Kasumi.Buried.Moment.interior_ordered
#print axioms Kasumi.Buried.Moment.optimal_ordered
