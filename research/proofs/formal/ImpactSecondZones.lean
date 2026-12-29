import ImpactSecondBudget

noncomputable section
namespace Kasumi.Impact.Film.Second
open Coupled Wedge MeasureTheory

/-! Fluid and solid states selected by the moving interfaces. The
selection records both the thermodynamic state and the normal speed.
Values used outside the given material play no role. -/

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool)

def liquidZone (S : Stack) (z : X) : Fluid × ℝ :=
  let rest := (S.liquid,0)
  let post := (S.water.post,S.water.v)
  if z 0 ≤ S.arrive then
    if z 0 ≤ 0 then rest else if z 1 ≤ pos (path 0 0 S.water.s) (z 0) then post else rest
  else if S.water.delta S.load = 0 then post
  else if z 1 ≤ pos (reverseLine S) (z 0) then post else (S.water.out S.load,S.speed)

def solidZone (S : Stack) (z : X) :=
  if z 0 ≤ S.arrive then 0
  else if z 1 ≤ pos (path S.depth S.arrive S.solid.c) (z 0) then S.speed else 0

theorem zones (z : X) :
    (S.material z = .liquid →
      state d w b i z = wet d (liquidZone S z).1 (liquidZone S z).2 b i) ∧
    (S.material z = .solid → state d w b i z = plate d S.solid (solidZone S z) b) := by
  have he : (initialGas w).east = still 0 := rfl
  have hx : (sheet d b i (travel S)).east = still S.depth := rfl
  by_cases ht : z 0 ≤ S.arrive
  · by_cases h : z 0 ≤ 0
    · simp only [state,Stack.material,liquidZone,solidZone,if_pos ht,if_pos h,waiting,
        sheet,Row.atPoint,Row.east,he,still_pos]
      split_ifs <;> simp [support,sheet,Row.atPoint]
    simp only [state,Stack.material,liquidZone,solidZone,if_pos ht,if_neg h,crossing,
      sheet,Row.atPoint,Row.east,hx,w.gas_ends.2.1]
    simp only [travel,sheet,Row.atPoint,Row.east,path_pos,zero_add,sub_zero,still_pos]
    split_ifs <;> simp [support,sheet,Row.atPoint]
  simp only [state,Stack.material,liquidZone,solidZone,if_neg ht,coupled,
    sheet,Row.atPoint,Row.east,(return_ends d S b i).2.1,w.gas_ends.2.1]
  simp only [moving,sheet,Row.atPoint,Row.east,aligned,path_pos,zero_add,sub_zero]
  split
  · split
    · simp
    simp only [returnFlow]
    split
    · simp [sheet,Row.atPoint]
    simp only [sheet,Row.atPoint,Row.east]
    split <;> simp
  split <;> simp

theorem zone_speed (S : Stack) (ho : S.Oriented) (z : X) : solidZone S z < S.solid.c := by
  unfold solidZone
  split_ifs <;> first | exact S.solid.speed | exact ho

theorem material_measurable (S : Stack) (m : Matter) :
    MeasurableSet {z | S.material z = m} := by
  let f : Matter → ℝ := fun x => if x = m then 1 else 0
  have hf : Measurable (fun z => f (S.material z)) := by
    unfold Stack.material
    simp only [apply_ite f]
    repeat' first | exact measurable_const | apply Measurable.ite | apply measurableSet_le | fun_prop
  convert (measurableSet_singleton (1 : ℝ)).preimage hf using 1
  ext z
  by_cases h : S.material z = m <;> simp [f,h]

theorem liquid_measurable (S : Stack) (f : Fluid → ℝ) :
    Measurable (fun z => f (liquidZone S z).1) := by
  simp only [liquidZone,apply_ite Prod.fst,apply_ite f,pos]
  split
  · repeat' first | exact measurable_const | apply Measurable.ite | apply measurableSet_le | fun_prop
  repeat' first | exact measurable_const | apply Measurable.ite | apply measurableSet_le | fun_prop

theorem solid_measurable (S : Stack) (f : ℝ → ℝ) :
    Measurable (fun z => f (solidZone S z)) := by
  simp only [solidZone,apply_ite f,pos]
  repeat' first | exact measurable_const | apply Measurable.ite | apply measurableSet_le | fun_prop

end Kasumi.Impact.Film.Second
#print axioms Kasumi.Impact.Film.Second.zones
#print axioms Kasumi.Impact.Film.Second.zone_speed
#print axioms Kasumi.Impact.Film.Second.material_measurable
#print axioms Kasumi.Impact.Film.Second.liquid_measurable
#print axioms Kasumi.Impact.Film.Second.solid_measurable
