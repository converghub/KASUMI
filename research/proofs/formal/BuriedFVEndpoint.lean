import BuriedFVIdentification

/-! Uniqueness of the coupled nonlinear implicit equation among all positive three-phase endpoints, before imposing any two-coordinate reduction. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable {a : Range} {p t z d : ℝ}
variable (D B α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

open EulerRay (vel)
open PhaseDrag (lap)
variable {q r : Cell} {h : ℝ}

theorem power_diff (hk : link q = link r) (hv : vel q = vel r) (i : I) :
    power L hL q i-power L hL r i =
    -(lap mix (temperatureOf q) i-lap mix (temperatureOf r) i) := by
  have he : (q i).v=(r i).v := congrFun hv i
  rw [power,power,he,hk,hv,sameTemp,sameTemp]
  ring

theorem backward_column (hs : SourceStep L hL h (phase a D B α z d) q q) (i : I) (k : V) :
    weight a i*(col q k i-col (phase a D B α z d) k i) = h*(-lap (link q) (col q k) i) := by
  have hm := hs.mom i k
  rw [momentum,momentum,hs.mass,←mul_sub] at hm
  exact hm

theorem backward_link (hh : 0 ≤ h) (w : Box a z d)
    (hs : SourceStep L hL h (phase a D B α z d) q q) :
    link q=SlipLink.resistance kappa 1 := by
  apply plateau_reached D B α q w
  apply back_norm hh (drag_law q)
  intro i
  unfold centered
  rw [lap_centre,sub_sub_sub_cancel_right]
  exact backward_column D B α L hL hs i 1

theorem backward_vel (hh : 0 ≤ h) (w : Box a z d)
    (hs : SourceStep L hL h (phase a D B α z d) q q)
    (hr : SourceStep L hL h (phase a D B α z d) r r) : vel q = vel r := by
  have hk := (backward_link D B α L hL hh w hs).trans
    (backward_link D B α L hL hh w hr).symm
  have hu (k : V) : col q k=col r k := by
    apply back_unique (a:=a) hh (drag_law q)
    intro i
    have hq := backward_column D B α L hL hs i k
    rw [hk] at hq ⊢
    linear_combination hq - backward_column D B α L hL hr i k
  exact funext fun i => funext fun k => congrFun (hu k) i

theorem backward_unique_local (hh : 0 ≤ h) (w : Box a z d)
    (hs : SourceStep L hL h (phase a D B α z d) q q)
    (hr : SourceStep L hL h (phase a D B α z d) r r) : q=r := by
  have hk := (backward_link D B α L hL hh w hs).trans
    (backward_link D B α L hL hh w hr).symm
  have hm (i : I) := (hs.mass i).trans (hr.mass i).symm
  have hv := backward_vel D B α L hL hh w hs hr
  apply fixed_recovery hm hv
  apply back_unique (a:=a) hh exchange_law
  intro i
  have hs' : totalE L hL q i-totalE L hL r i =
      weight a i*(temperatureOf q i-temperatureOf r i) := by
    rw [energy_value,energy_value,←exact_temperature q i,←exact_temperature r i,
      hs.mass,hr.mass,hv]
    change weight a i*temperatureOf q i+L i+weight a i*EulerRay.kinetic (vel r i) -
      (weight a i*temperatureOf r i+L i+weight a i*EulerRay.kinetic (vel r i)) = _
    ring
  rw [←hs',←power_diff L hL hk hv]
  linear_combination hs.energy i - hr.energy i

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.power_diff
#print axioms Kasumi.BuriedFV.backward_column
#print axioms Kasumi.BuriedFV.backward_link
#print axioms Kasumi.BuriedFV.backward_vel
#print axioms Kasumi.BuriedFV.backward_unique_local
