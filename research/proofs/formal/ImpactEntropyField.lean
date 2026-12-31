import ImpactEntropyStages

/-! The material is determined by the moving contacts even if the
two fluids have identical equations of state. The ties are resolved as
in the original physical field. The mass current may be weighted by
arbitrary functions of specific entropy, independently in the two fluids,
and by any constant in the solid. -/
noncomputable section
namespace Kasumi.Impact
open Coupled Wedge MeasureTheory

inductive Matter
  | gas
  | liquid
  | solid
  deriving DecidableEq

namespace Stack

def material (S : Stack) (z : X) : Matter :=
  if z 0 ≤ S.arrive then
    if z 0 ≤ 0 then
      if z 1 ≤ 0 then .gas else if z 1 ≤ S.depth then .liquid else .solid
    else if z 1 ≤ S.depth then
      if z 1 ≤ S.water.v * z 0 then .gas else .liquid
    else .solid
  else if z 1 ≤ S.depth + S.speed * (z 0 - S.arrive) then
    if z 1 ≤ S.water.v * z 0 then .gas else .liquid
  else .solid

def response (S : Stack) (G W : ℝ → ℝ) (u : ℝ) (B : Body) (z : X) :=
  match S.material z with
  | .gas => G (specific S.gas.a.g B z)
  | .liquid => W (specific S.liquid.g B z)
  | .solid => u

end Stack

variable {S : Stack} (w : Window S) (G W : ℝ → ℝ) (u : ℝ) (φ : Scalar)

namespace Entropy

theorem first : initialCut w G W u φ 0 = middleCut w G W u φ 0 := by
  have h := S.gas.trackCut_start S.liquid.load S.gasSignal 0 0 (still w.left)
    (path 0 0 S.water.v) G φ (path_start _ _ _)
  simp only [initialCut,middleCut,gasCut,h,Incident.forwardCut,cut,still_pos,path_start,
    slice_zero,mul_zero,add_zero,zero_add,add_assoc]
  rfl

theorem second : middleCut w G W u φ S.arrive = finalCut w G W u φ S.arrive := by
  have h := S.water.trackCut_start S.load S.liquidSignal S.depth S.arrive
    (path 0 0 S.water.v) (path S.depth S.arrive S.speed) W φ (path_start _ _ _)
  simp only [middleCut,finalCut,h,Incident.forwardCut,cut,still_pos,path_start,path_pos,
    sub_zero,zero_add,S.timing,sub_self,mul_zero,add_zero,slice_zero]

theorem ends (hs : w.Supported φ) :
    initialCut w G W u φ w.start = 0 ∧ finalCut w G W u φ w.finish = 0 := by
  have ha : ∀ z : X, z 0 = w.start → φ z = 0 := fun z he => hs z (fun hz => hz.1.ne he.symm)
  have hb : ∀ z : X, z 0 = w.finish → φ z = 0 := fun z he => hs z (fun hz => hz.2.1.ne he)
  simp only [initialCut,finalCut,gasCut,Incident.forwardCut,cut_zero ha,cut_zero hb,
    Incident.trackCut_zero _ _ _ _ _ _ _ _ hb,add_zero,and_self]

end Entropy

namespace Window
open Entropy

def transport : Current := fun k z => S.response G W u (w.field z) z * mass (w.field z) k z

def gasDefect :=
  incidentSource w G φ + (gasSource G φ S 0 S.arrive + gasSource G φ S S.arrive w.finish)

def liquidDefect := transmittedSource W φ S + liquidSource w W φ

theorem transport_eq :
    Wedge.work φ (w.transport G W u) =
      across S.arrive (across 0 (Entropy.initial w G W u φ) (middle w G W u φ)) (Entropy.final w G W u φ) := by
  funext z
  have e : Wedge.work φ (w.transport G W u) z =
      S.response G W u (w.field z) z * Wedge.work φ (mass (w.field z)) z := by
    simp only [Wedge.work,transport,mul_assoc,Finset.mul_sum]
  rw [e]
  by_cases h : z 0 ≤ S.arrive
  · by_cases k : z 0 ≤ 0
    · simp only [across,field,Stack.response,Stack.material,if_pos h,if_pos k,
        before,Entropy.initial,beside,sample,Incident.forwardPair,Row.atPoint,Row.east,still_pos]
      split_ifs <;> rfl
    simp only [across,field,Stack.response,Stack.material,if_pos h,if_neg k,
      during,middle,beside,sample,Incident.forwardPair,Row.atPoint,Row.east,
      w.gas_ends.2.1,still_pos,path_pos,sub_zero,zero_add]
    split_ifs <;> rfl
  simp only [across,field,Stack.response,Stack.material,if_neg h,
    after,Entropy.final,beside,sample,Row.atPoint,Row.east,w.gas_ends.2.1,
    (liquid_ends (S := S)).2.1,path_pos,sub_zero,zero_add]
  split_ifs <;> rfl

theorem weighted (h : S.Oriented) (hp : ContDiff ℝ 1 φ) (hs : w.Supported φ) :
    IntegrableOn (Wedge.work φ (w.transport G W u)) w.box volume ∧
    (∫ z in w.box, Wedge.work φ (w.transport G W u) z) +
      (w.gasDefect G φ + w.liquidDefect W φ) = 0 := by
  have p := initial_balance w G W u hp hs
  have q := middle_balance w G W u hp hs
  have r := final_balance w G W u h hp hs
  have j := p.append q w.early.le S.time_pos.le (first w G W u φ)
  have k := j.append r (w.early.le.trans S.time_pos.le) w.late.le (second w G W u φ)
  rw [w.transport_eq G W u φ]
  refine ⟨k.integrable,?_⟩
  obtain ⟨ha,hb⟩ := Entropy.ends w G W u φ hs
  have t := k.equation
  rw [ha,hb,sub_zero,add_zero] at t
  unfold bulk at t
  unfold gasDefect liquidDefect box
  linear_combination t

end Window
end Kasumi.Impact
#print axioms Kasumi.Impact.Entropy.first
#print axioms Kasumi.Impact.Entropy.second
#print axioms Kasumi.Impact.Entropy.ends
#print axioms Kasumi.Impact.Window.transport_eq
#print axioms Kasumi.Impact.Window.weighted
