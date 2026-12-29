import ImpactReleaseStages
import ImpactFieldIntegral

/-! Both constituents select the same material at every event. The fan
is selected only at times strictly after its vertex. As in the other
rows, the left cell owns the common axial face. -/
noncomputable section
namespace Kasumi.Impact.Film.Release
open Coupled Wedge

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool) (z : X)

def fanPair (S : Stack) := system d S.water.post S.water.v S.depth S.arrive b

def fanRegion := region S.arrive w.finish (reverseLine S) (forward S)

def afterPair : Mixture Bool :=
  if z 1 ≤ pos (forward S) (z 0) then
    if z 1 ≤ pos (reverseLine S) (z 0) then ribbonPair d b z (upstream w)
    else fanPair d b S
  else ribbonPair d b z (downstream w)

def fieldPair : Mixture Bool :=
  if z 0 ≤ S.arrive then
    if z 0 ≤ 0 then ribbonPair d b z (waiting w) else ribbonPair d b z (crossing w)
  else afterPair d w b z

def field : Body :=
  if z 0 ≤ S.arrive then
    if z 0 ≤ 0 then (sheet d b i (waiting w)).atPoint z
    else (sheet d b i (crossing w)).atPoint z
  else (after d w b i).atPoint z

def flux (j : Channel) : Current := fun k p => j.flow (field d w b i p) k p

theorem field_phase :
    (fieldPair d w b z).phase i = field d w b i z := by
  rw [fieldPair,field]
  split
  · split <;> exact pair_phase d b i z _
  rw [afterPair,after,Row.atPoint,Row.atPoint]
  change _ = if z 1 ≤ pos (forward S) (z 0) then
    if z 1 ≤ pos (reverseLine S) (z 0) then (sheet d b i (upstream w)).atPoint z
    else (fanPair d b S).phase i
    else (sheet d b i (downstream w)).atPoint z
  split_ifs <;> first | rfl | exact pair_phase d b i z _

theorem fan_ordered (hn : Expanding S) :
    Ordered S.arrive w.finish (reverseLine S) (forward S) := by
  rw [(positions hn).1,(positions hn).2]
  exact widening _ _ _ _ (S.water.range _) hn

theorem fan_sound (hn : Expanding S) (hz : z ∈ fanRegion w) (ht : S.arrive < z 0) :
    0 < Fan.C S.water.post S.water.v (Fan.xi S.depth S.arrive z) := by
  rw [fanRegion,(positions hn).1,(positions hn).2] at hz
  exact sound _ _ _ _ (S.water.range _) hz ht

theorem field_system (h : S.Oriented) (hn : Expanding S) (hz : z ∈ w.box) :
    System (fieldPair d w b z) z := by
  rw [fieldPair]
  split
  · rename_i ha
    split
    · simp only [ribbonPair,waiting,support,initialGas,Row.atPoint]
      split_ifs
      all_goals first
        | exact mirror_system ((S.gas.before_smooth S.gasSignal 0 0 S.gas_signal).interior z).equations
        | exact mirror_system ((S.gas.incoming_smooth S.f 0 0 S.smooth_f).interior z).equations
        | exact bath_system d S.liquid 0 b z
        | exact mirror_system (plate_equations d S.solid S.solid.speed b z)
    rename_i ht
    apply pair_system (crossing_valid d w) b (lt_of_not_ge ht)
    obtain ⟨_,_,hl,hr,_⟩ := sheet_ends d w b false
    rw [hl,hr]
    exact ⟨⟨(lt_of_not_ge ht).le,ha⟩,hz.2⟩
  rename_i ha
  have ht := lt_of_not_ge ha
  have ht' : z 0 ∈ Set.Icc S.arrive w.finish := ⟨ht.le,hz.1.2⟩
  rw [afterPair]
  split
  · rename_i hr
    split
    · rename_i hl
      apply pair_system (before_valid d w hn) b ht
      rw [show (sheet d b false (upstream w)).west = still w.left from w.gas_ends.1]
      exact ⟨ht',⟨hz.2.1.1,hl⟩,hz.2.2⟩
    rename_i hl
    exact flow d _ _ _ _ b ht (fan_sound w z hn ⟨ht',⟨(lt_of_not_ge hl).le,hr⟩,hz.2.2⟩ ht)
  rename_i hr
  exact pair_system (ahead_valid d w h) b ht ⟨ht',⟨(lt_of_not_ge hr).le,hz.2.1.2⟩,hz.2.2⟩

theorem field_density (h : S.Oriented) (hn : Expanding S) (hz : z ∈ w.box) :
    0 < (field d w b i z).ρ z := by
  rw [←field_phase]
  exact ((field_system d w b z h hn hz).eqs i).density

end Kasumi.Impact.Film.Release
#print axioms Kasumi.Impact.Film.Release.field_phase
#print axioms Kasumi.Impact.Film.Release.fan_ordered
#print axioms Kasumi.Impact.Film.Release.fan_sound
#print axioms Kasumi.Impact.Film.Release.field_system
#print axioms Kasumi.Impact.Film.Release.field_density
