import ImpactReleaseLawTimeline
import ImpactSecondPhysical
import ImpactReleaseFieldSystem

/-! A comparison with the ordinary liquid film is valid exactly off
the fan. On the tail itself the selected state is the fan state,
whereas on the head the upstream plateau is selected. -/
noncomputable section
namespace Kasumi.Impact.Film.Release.Second
open Coupled Wedge
open Kasumi.Impact.Film.Second (observe observe_across observe_beside)

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool) {z : X}

abbrev inFan (S : Stack) (z : X) :=
  S.arrive < z 0 ∧ pos (reverseLine S) (z 0) < z 1 ∧ z 1 ≤ pos (forward S) (z 0)

def fanBody (S : Stack) := branch d S.water.post S.water.v S.depth S.arrive b i

theorem layers (hn : Expanding S) (ht : S.arrive < z 0) (he : z 0 ≤ w.finish) :
    pos (path 0 0 S.water.v) (z 0) ≤ pos (reverseLine S) (z 0) ∧
    pos (reverseLine S) (z 0) ≤ pos (forward S) (z 0) ∧
    pos (forward S) (z 0) ≤ pos (aligned S) (z 0) := by
  have h : z 0 ∈ Set.Icc S.arrive w.finish := ⟨ht.le,he⟩
  exact ⟨w.before_return (ne_of_lt hn) _ h,paths_ordered (S.water.rear_order S.load).1 le_rfl _ h,
    paths_ordered (S.water.rear_order S.load).2.le le_rfl _ h⟩

theorem select {α : Type} (G U F V D : α) (hn : Expanding S)
    (ht : S.arrive < z 0) (he : z 0 ≤ w.finish) :
    (if z 1 ≤ pos (forward S) (z 0) then
      if z 1 ≤ pos (reverseLine S) (z 0) then
        if z 1 ≤ pos (path 0 0 S.water.v) (z 0) then G else U
      else F
    else if z 1 ≤ pos (aligned S) (z 0) then V else D) =
    if inFan S z then F
    else if z 1 ≤ pos (aligned S) (z 0) then
      if z 1 ≤ pos (path 0 0 S.water.v) (z 0) then G
      else if z 1 ≤ pos (reverseLine S) (z 0) then U else V
    else D := by
  obtain ⟨hl,hm,hr⟩ := layers w hn ht he
  by_cases h : z 1 ≤ pos (reverseLine S) (z 0)
  · simp only [inFan,not_lt.mpr h,h,h.trans hm,(h.trans hm).trans hr,if_true,
      false_and,and_false,if_false]
  have hg := not_le.mpr (hl.trans_lt (not_le.mp h))
  simp only [inFan,ht,not_le.mp h,true_and,if_neg h,if_neg hg]

theorem state_selection (hn : Expanding S) (hz : z ∈ w.box) :
    field d w b i z =
      if inFan S z then fanBody d b i S else Film.Second.state d w b i z := by
  by_cases ht : z 0 ≤ S.arrive
  · simp only [field,Film.Second.state,inFan,not_lt.mpr ht,false_and,if_false,if_pos ht]
  simp only [field,Film.Second.state,if_neg ht,after,upstream,downstream,cell,
    coupled,returnFlow,if_neg (ne_of_lt hn),sheet,Row.atPoint,Row.east,w.gas_ends.2.1]
  exact select w _ _ _ _ _ hn (not_le.mp ht) hz.1.2

theorem tile_selection (hn : Expanding S) (hz : z ∈ w.box) (k : Slot) :
    observe (run d w b i) k z =
      if inFan S z then observe (expansion d w b i) k z
      else observe (Film.Second.run d w b i) k z := by
  by_cases ht : z 0 ≤ S.arrive
  · simp only [run,Film.Second.run,observe_across,inFan,not_lt.mpr ht,false_and,if_false,if_pos ht]
  simp only [run,Film.Second.run,observe_across,if_neg ht,late,beforeFan,beyondFan,
    Film.Second.late,Film.Second.rebound,if_neg (ne_of_lt hn),observe_beside]
  exact select w _ _ _ _ _ hn (not_le.mp ht) hz.1.2

theorem fan_material (hn : Expanding S) (hz : z ∈ w.box) (hf : inFan S z) :
    S.material z = .liquid := by
  obtain ⟨hl,_,hr⟩ := layers w hn hf.1 hz.1.2
  have hg := not_le.mpr (hl.trans_lt hf.2.1)
  have ha := hf.2.2.trans hr
  simp only [aligned,path_pos,zero_add,sub_zero] at hg ha
  rw [Stack.material,if_neg (not_le.mpr hf.1),if_pos ha,if_neg hg]

theorem selected_sound (hn : Expanding S) (hz : z ∈ w.box) (hf : inFan S z) :
    0 < Fan.C S.water.post S.water.v (Fan.xi S.depth S.arrive z) :=
  fan_sound w z hn ⟨⟨hf.1.le,hz.1.2⟩,⟨hf.2.1.le,hf.2.2⟩,hz.2.2⟩ hf.1

end Kasumi.Impact.Film.Release.Second
#print axioms Kasumi.Impact.Film.Release.Second.layers
#print axioms Kasumi.Impact.Film.Release.Second.select
#print axioms Kasumi.Impact.Film.Release.Second.state_selection
#print axioms Kasumi.Impact.Film.Release.Second.tile_selection
#print axioms Kasumi.Impact.Film.Release.Second.fan_material
#print axioms Kasumi.Impact.Film.Release.Second.selected_sound
