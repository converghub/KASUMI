import FanSensitivity

noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord

open Buried (Train testSum)
open BuriedWeak (times Index site finish boundary ok)
open BuriedFV (lower_admits upper_admits)
variable {a : Range} {p q x t : ℝ} (hp : Admits a p) (hq : Admits a q) (hle : p ≤ q)
  (ht : t ∈ times a)

def travel (a : Range) (t x : ℝ) := x+t+2*window a
def sideLoad (a : Range) (t x : ℝ) := load a-guard a*(outer t-x)
def lever (a : Range) (p : ℝ) := meet a p 0+2*window a
def station (a : Range) (t : ℝ) := meet a a.lo t

theorem at_meet (a : Range) (p t : ℝ) : travel a t (meet a p t)=lever a p := by
  unfold travel lever meet
  ring

include hp
theorem lever_bound : 3/16 ≤ lever a p := by
  unfold lever meet
  linarith only [(Buried.extent hp).1,(Buried.space hp).1,window_pos a]

theorem lever_pos : 0 < lever a p := by linarith only [lever_bound hp]

theorem travel_shock (t : ℝ) :
    compressed p*core a p t = upstream p*travel a t (core a p t) := by
  rw [(Buried.inside hp t).1]
  unfold travel core lag
  linear_combination -(2*window a+t)*(Buried.mass_jump hp).1

theorem travel_load (t : ℝ) :
    upstream p*travel a t (meet a p t)=sideLoad a t (meet a p t) := by
  have hh := travel_shock hp t
  unfold travel at hh
  unfold travel sideLoad
  linear_combination Buried.junction hp t-hh

include ht
theorem feed_station : core a p t < station a t ∧ station a t ≤ meet a p t := by
  have hh := lower_admits a
  constructor
  · unfold station meet
    linarith only [(Buried.extent hh).1,(Buried.space hh).1,ht.2,window_lt a,core_short hp ht]
  have hd := mul_le_mul_of_nonneg_right (up_order hh hp hp.1) (lever_pos hh).le
  rw [←at_meet a a.lo t] at hd
  apply le_of_mul_le_mul_left _ (Buried.lower_density hp)
  have hl := travel_load hh t
  have hr := travel_load hp t
  unfold travel sideLoad at hl hr
  unfold travel at hd
  unfold station
  linarith only [hl,hr,hd]

omit hp in
theorem station_inside : station a t ∈ Ioo (0:ℝ) 2 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Buried.partition (lower_admits a) ht
  exact ⟨h₁.trans h₂,h₃.trans h₄⟩

end Kasumi.Fan
#print axioms Kasumi.Fan.at_meet
#print axioms Kasumi.Fan.lever_bound
#print axioms Kasumi.Fan.lever_pos
#print axioms Kasumi.Fan.travel_shock
#print axioms Kasumi.Fan.travel_load
#print axioms Kasumi.Fan.feed_station
#print axioms Kasumi.Fan.station_inside
