import ImpactActualHeat

/-! Identify the constituent at each space-time point, including
ties in the moving-face convention. The gas is unchanged from the
wave solution, the wetted region contains two distinct streams,
and the plate uses its physical material map. -/
noncomputable section
namespace Kasumi.Impact.Solution
open Coupled Wedge Film

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool) (z : X)

def wetCase (S : Stack) (B : Body) : Prop :=
  (∃ a : Fluid, ∃ u : ℝ, a.g = S.liquid.g ∧ B = wet d a u b i) ∨
  (B = Release.branch d S.water.post S.water.v S.depth S.arrive b i ∧
    S.arrive < z 0 ∧ 0 < Fan.C S.water.post S.water.v (Fan.xi S.depth S.arrive z))

def plateSpeed (S : Stack) (z : X) :=
  if z 0 ≤ S.arrive then 0 else if z 1 ≤ S.depth + S.solid.c * (z 0-S.arrive) then S.speed else 0

def kind (B : Body) : Prop :=
  match S.material z with
  | .gas => B = w.field z
  | .liquid => wetCase d b i z S B
  | .solid => B = plate d S.solid (plateSpeed S z) b

theorem before_kind (ht : z 0 ≤ S.arrive) : kind d w b i z (field d w b i z) := by
  have e : field d w b i z = if z 0 ≤ 0 then (sheet d b i (waiting w)).atPoint z
      else (sheet d b i (crossing w)).atPoint z := by
    unfold field
    split <;> simp only [Release.field,Film.field,if_pos ht]
  rw [e]
  by_cases hl : z 0 ≤ 0
  · simp only [kind,Stack.material,Window.field,if_pos ht,if_pos hl,waiting,support,initialGas,
      Window.before,sheet,Row.atPoint,Row.east,still_pos,plateSpeed]
    split_ifs <;> first | rfl | exact .inl ⟨S.liquid,0,rfl,rfl⟩
  simp only [kind,Stack.material,Window.field,if_pos ht,if_neg hl,crossing,support,travel,
    Window.during,sheet,Row.atPoint,Row.east,w.gas_ends.2.1,still_pos,plateSpeed,
    path_pos,sub_zero,zero_add]
  split_ifs <;> first
    | rfl
    | exact .inl ⟨S.liquid,0,rfl,rfl⟩
    | exact .inl ⟨S.water.post,S.water.v,rfl,rfl⟩

theorem arrival_kind (ht : S.arrive < z 0) (hn : Nonexpanding S) :
    kind d w b i z (field d w b i z) := by
  rw [field,if_neg (not_lt.mpr hn),Film.field,if_neg (not_le.mpr ht)]
  simp only [kind,Stack.material,Window.field,if_neg (not_le.mpr ht),coupled,moving,
    Window.after,Window.solid,sheet,Row.atPoint,Row.east,w.gas_ends.2.1,
    (Window.liquid_ends (S := S)).2.1,plateSpeed,aligned,returnFlow]
  by_cases he : S.water.delta S.load = 0 <;>
    simp only [he,if_true,if_false,sheet,Row.atPoint,Row.east,aligned,path_pos,zero_add,
      sub_zero] <;>
    split_ifs <;> first
      | rfl
      | exact .inl ⟨S.water.post,S.water.v,rfl,rfl⟩
      | exact .inl ⟨S.water.out S.load,S.speed,S.water.out_g _,rfl⟩

theorem expanding_kind (ht : S.arrive < z 0) (hn : Release.Expanding S)
    (hz : z ∈ w.box) : kind d w b i z (field d w b i z) := by
  have hi : z 0 ∈ Set.Icc S.arrive w.finish := ⟨ht.le,hz.1.2⟩
  have h₀ := w.before_return (ne_of_lt hn) (z 0) hi
  have h₁ := Release.fan_ordered w hn (z 0) hi
  have h₂ := paths_ordered (x := S.depth) (t := S.arrive) (S.water.rear_order S.load).2.le
    (le_refl S.arrive) (z 0) hi
  have hk : z 1 ≤ pos (Release.forward S) (z 0) → ¬z 1 ≤ pos (reverseLine S) (z 0) →
      wetCase d b i z S (Release.branch d S.water.post S.water.v S.depth S.arrive b i) :=
    fun hr hl => .inr ⟨rfl,ht,Release.fan_sound w z hn
      ⟨hi,⟨(lt_of_not_ge hl).le,hr⟩,hz.2.2⟩ ht⟩
  simp only [reverseLine,Release.forward,path_pos,sub_zero,zero_add] at h₀ h₁ h₂ hk
  rw [←Stack.speed] at h₂
  unfold Release.Expanding at hn
  rw [field,if_pos hn,Release.field,if_neg (not_le.mpr ht)]
  simp only [kind,Stack.material,Window.field,if_neg (not_le.mpr ht),Release.after,Release.cell,
    Release.upstream,Release.downstream,moving,Window.after,Window.solid,sheet,Row.atPoint,
    Row.east,w.gas_ends.2.1,(Window.liquid_ends (S := S)).2.1,plateSpeed,aligned,reverseLine,
    Release.forward,path_pos,zero_add,sub_zero]
  split_ifs <;> first
    | rfl
    | exact .inl ⟨S.water.post,S.water.v,rfl,rfl⟩
    | exact .inl ⟨S.water.out S.load,S.speed,S.water.out_g _,rfl⟩
    | exact hk (by assumption) (by assumption)
    | exfalso; order

theorem classification (hz : z ∈ w.box) : kind d w b i z (field d w b i z) := by
  rcases le_or_gt (z 0) S.arrive with ht|ht
  · exact before_kind d w b i z ht
  rcases le_or_gt 0 (S.water.delta S.load) with hn|hn
  · exact arrival_kind d w b i z ht hn
  exact expanding_kind d w b i z ht hn hz

end Kasumi.Impact.Solution
#print axioms Kasumi.Impact.Solution.before_kind
#print axioms Kasumi.Impact.Solution.arrival_kind
#print axioms Kasumi.Impact.Solution.expanding_kind
#print axioms Kasumi.Impact.Solution.classification
