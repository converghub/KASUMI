import ImpactTwinField

/-! Identify the selected gas branch, including the moving contact
owned by the left cell. Drag and both bulk dissipation densities are
zero there, even for a nonconstant incident transverse profile. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Coupled Wedge Film

variable {S T : Stack} {u : Window S} {v : Window T} {z : X}

theorem gas_selection (d : Setup) (u : Window S) (j : Bool)
    (ht : 0 < z 0) (he : z 0 ≤ u.finish)
    (hx : z 1 ≤ pos (path 0 0 S.water.v) (z 0)) :
    Solution.pair d u j z = mirror (u.gas.atPoint z) := by
  simp only [Solution.pair,ite_apply,Release.fieldPair,fieldPair,if_neg (not_le.mpr ht)]
  by_cases h : z 0 ≤ S.arrive
  · have hr : z 1 ≤ pos (still S.depth) (z 0) :=
      hx.trans (sheet_ordered (travel_valid d S) j false _ ⟨ht.le,h⟩)
    simp only [if_pos h,Film.crossing,travel,ribbonPair,sheet,Row.east,
      if_pos hr,u.gas_ends.2.1,if_pos hx,ite_self]
  have hy : z 0 ∈ Set.Icc S.arrive u.finish := ⟨(lt_of_not_ge h).le,he⟩
  simp only [if_neg h]
  split
  · rename_i hn
    have hl : z 1 ≤ pos (reverseLine S) (z 0) :=
      hx.trans (u.before_return (ne_of_lt hn) _ hy)
    have hr : z 1 ≤ pos (Release.forward S) (z 0) :=
      hl.trans (Release.fan_ordered u hn _ hy)
    simp only [Release.afterPair,if_pos hr,if_pos hl,Release.upstream,ribbonPair,
      sheet,u.gas_ends.2.1,if_pos hx]
  rename_i hn
  have hr := sheet_ordered (return_valid d u (le_of_not_gt hn)) j false _ hy
  rw [(return_ends d S j false).1] at hr
  simp only [coupled,ribbonPair,sheet,Row.east,if_pos (hx.trans hr),u.gas_ends.2.1,if_pos hx]

theorem gas_interior (d : Setup) (u : Window S) (j : Bool) (hz : z ∈ u.box)
    (hg : ¬ downstream S z) :
    ∃ B, Solution.pair d u j z = mirror B ∧ Interior B z := by
  unfold downstream at hg
  by_cases ht : z 0 ≤ 0
  · rw [if_pos ht] at hg
    refine ⟨(initialGas u).atPoint z,?_,?_⟩
    · simp only [Solution.pair,ite_apply,Release.fieldPair,fieldPair,
        if_pos (ht.trans S.time_pos.le),if_pos ht,waiting,initialGas,ribbonPair,
        sheet,Row.east,still_pos,if_pos (le_of_not_gt hg),ite_self]
    rw [initialGas,Row.atPoint]
    split
    · exact (S.gas.before_smooth S.gasSignal 0 0 S.gas_signal).interior z
    exact (S.gas.incoming_smooth S.f 0 0 S.smooth_f).interior z
  rw [if_neg ht] at hg
  have hx := le_of_not_gt hg
  refine ⟨u.gas.atPoint z,gas_selection d u j (lt_of_not_ge ht) hz.1.2 hx,?_⟩
  apply row_interior (u.gas_valid le_rfl le_rfl) (lt_of_not_ge ht)
  rw [u.gas_ends.1,u.gas_ends.2.1]
  exact ⟨⟨(lt_of_not_ge ht).le,hz.1.2⟩,⟨hz.2.1.1,hx⟩,hz.2.2⟩

theorem gas_zero (d : Setup) (u : Window S) (j : Bool) (hz : z ∈ u.box)
    (hg : ¬ downstream S z) :
    drag (Solution.pair d u j z) z = 0 ∧ ∀ i, loss (Solution.pair d u j z) i z = 0 := by
  obtain ⟨B,hB,hi⟩ := gas_interior d u j hz hg
  rw [hB]
  constructor
  · simp [drag,PhaseDrag.heat,mirror]
  intro i
  simp [loss,mirror,hi.loss]

namespace Common

theorem bulk_eq (p : Common S T) (w : Shared u v) (d : Setup) (j : Bool)
    (hz : z ∈ u.box) :
    drag (Solution.pair d u j z) z = drag (Solution.pair d v j z) z ∧
    ∀ i, loss (Solution.pair d u j z) i z = loss (Solution.pair d v j z) i z := by
  by_cases h : downstream S z
  · rw [p.pair_eq d j w h]
    exact ⟨rfl,fun _ => rfl⟩
  obtain ⟨a,b⟩ := gas_zero d u j hz h
  obtain ⟨c,e⟩ := gas_zero d v j (w.box ▸ hz) (mt (p.domain z).mpr h)
  exact ⟨a.trans c.symm,fun i => (b i).trans (e i).symm⟩

end Common

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.gas_selection
#print axioms Kasumi.Impact.Echo.gas_interior
#print axioms Kasumi.Impact.Echo.gas_zero
#print axioms Kasumi.Impact.Echo.Common.bulk_eq
