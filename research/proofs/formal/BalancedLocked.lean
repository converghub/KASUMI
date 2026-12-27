import BalancedRank

noncomputable section
namespace Kasumi.Buried.Moment.Balanced
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {F G f g : ℝ → ℝ} {q m d t : ℝ} {r : Coords N}

def locked (a : Range) (N : ℕ) (d m : ℝ) :=
  (feasible a (signs (N:=N)) (N-1) ∩ {r | level r=d}) ∩ {r | rowSum r=N*m}

theorem compact_locked (a : Range) (N : ℕ) (d m : ℝ) :
    IsCompact (locked a N d m) :=
  ((compact_domain ..).inter_right (isClosed_eq (continuous_level _) continuous_const)).inter_right
    (isClosed_eq (w_cont _ continuous_id) continuous_const)

theorem locked_iff (hn : 0<N) (us : row r true=S.points) (ut : row r false=T.points) :
    r∈locked a N d m ↔ Pair N S T ∧ orientation S T N=d ∧ mean S=m := by
  have hs := (congrArg List.length us.symm).trans (count_row r true)
  have ht := (congrArg List.length ut.symm).trans (count_row r false)
  have he : level r=orientation S T N := by rw [level,signed_sum,us,ut];rfl
  have hv : rowSum r=N*m ↔ mean S=m := by
    rw [summed us,mean,hs,div_eq_iff (by positivity : (N:ℝ)≠0),mul_comm]
  change ((r∈feasible a signs (N-1) ∧ level r=d) ∧ rowSum r=N*m) ↔ _
  rw [feasible_iff r S T us ut,he,hv]
  exact ⟨fun h => ⟨⟨hs,ht,h.1.1⟩,h.1.2,h.2⟩,fun h => ⟨⟨h.1.matches',h.2.1⟩,h.2.2⟩⟩

variable (hr : r∈locked a N d m)
include hr
theorem locked_move (hn : 0<N) (u : Coords N) (hu : ∀ j, Admits a (u j))
    (he : ∀ i : Option (Fin N), anchor i u = anchor i r) : u∈locked a N d m := by
  refine ⟨⟨⟨hu,fun k => ?_⟩,?_⟩, (he none).trans hr.2⟩
  · exact (he (some ⟨k.val,by omega⟩)).trans (hr.1.1.2 k)
  have hh := he (some ⟨N-1,by omega⟩)
  simp only [anchor,constraint,Nat.sub_add_cancel hn] at hh
  exact Eq.trans (congrArg (fun z => (-1:ℝ)^N*z) hh) hr.1.2

theorem optimize_of_min (hn : 0<N) (hmin : IsMinOn (combined F G) (locked a N d m) r) :
    Optimize a r F G := by
  apply Or.inl
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [nearby a r hr.1.1.1] with u hu he
  simp only [Set.mem_setOf_eq,Function.comp_apply,Stationary.fix] at he ⊢
  exact hmin (locked_move hr hn (keep a r u) hu he)

theorem locked_small (hn : 2≤N) (us : row r true=S.points) (ut : row r false=T.points)
    (hf : Regular F f) (hg : Regular G g) (hi : Inside a r)
    (hmin : IsMinOn (combined F G) (locked a N d m) r)
    (hw : ∀ q, Free S q → Free T q → 0<force S q f+force T q g) :
    (allNodes S T).card≤N+1 :=
  small_nodes hi us ut hn ((locked_iff (by omega) us ut).mp hr).1 hf hg
    (optimize_of_min hr (by omega) hmin) hw

end Kasumi.Buried.Moment.Balanced
#print axioms Kasumi.Buried.Moment.Balanced.compact_locked
#print axioms Kasumi.Buried.Moment.Balanced.locked_iff
#print axioms Kasumi.Buried.Moment.Balanced.locked_move
#print axioms Kasumi.Buried.Moment.Balanced.optimize_of_min
#print axioms Kasumi.Buried.Moment.Balanced.locked_small
