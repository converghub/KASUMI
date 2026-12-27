import BuriedFVContraction

/-! Recover primitive variables from conserved coordinates. Dissipation traps every potential competitor in the fixed-coefficient part of the nonlinear drag law. -/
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
def col (q : Cell) (k : V) (i : I) := (q i).v k
def centered (B : ℝ) (q : Cell) (i : I) := col q 1 i-B
def temperatureOf (q : Cell) (i : I) := (q i).p/(q i).ρ

theorem sameTemp (q : Cell) : EulerRay.temp (g L hL) q = temperatureOf q := by
  ext i
  norm_num [EulerRay.temp,temperatureOf,g]

theorem cell_ext {q r : Cell} (hm : ∀ i, (q i).ρ = (r i).ρ)
    (hv : vel q = vel r) (hp : ∀ i, (q i).p = (r i).p) : q=r := by
  funext i
  have hs : (q i).v = (r i).v := congrFun hv i
  specialize hm i
  specialize hp i
  cases hq : q i with | mk m p v _ _ =>
    cases hr : r i with | mk M P V _ _ =>
      simp only [hq,hr] at hm hp hs
      subst M P V
      rfl

theorem exact_temperature (q : Cell) (i : I) :
    (q i).ρ*temperatureOf q i = (q i).p :=
  mul_div_cancel₀ _ (q i).density.ne'

theorem energy_value (q : Cell) (i : I) :
    totalE L hL q i = (q i).p + L i + (q i).ρ*EulerRay.kinetic (vel q i) := by
  norm_num [totalE,FrontHeat.E,FrontHeat.U,g,EulerRay.kinetic,vel]
  ring

theorem fixed_recovery {q r : Cell} (hm : ∀ i, (q i).ρ = (r i).ρ)
    (hv : vel q = vel r) (ht : temperatureOf q = temperatureOf r) : q=r := by
  refine cell_ext hm hv fun i => ?_
  rw [←exact_temperature q i,←exact_temperature r i,hm,ht]

theorem conserved_recovery {q r : Cell} (hm : ∀ i, (q i).ρ = (r i).ρ)
    (hv : ∀ i k, momentum q i k = momentum r i k)
    (he : ∀ i, totalE L hL q i = totalE L hL r i) : q=r := by
  have hs : vel q = vel r := by
    ext i k
    apply mul_left_cancel₀ (q i).density.ne'
    convert hv i k using 1
    rw [momentum,hm]
    rfl
  refine cell_ext hm hs fun i => ?_
  specialize he i
  rw [energy_value,energy_value,hm,hs] at he
  exact add_right_cancel (add_right_cancel he)

theorem zero_shift (a : Range) (z d : ℝ) :
    norm2 a (centered B (phase a D B α z d)) = 2*density a*z^2 := by
  simp [norm2,centered,col,flow,phase,weight,j,s,Fin.sum_univ_three]
  ring

theorem slip_test (q : Cell) :
    density a*((q 0).v 1-(q 1).v 1)^2 ≤ 2*norm2 a (centered B q) := by
  simp [norm2,centered,col,weight,j,Fin.sum_univ_three]
  have he : ((q 0).v 1-(q 1).v 1)^2 ≤
      2*(((q 0).v 1-B)^2 + 2*((q 1).v 1-B)^2 + ((q 2).v 1-B)^2) := by
    linarith only [sq_nonneg ((q 0).v 1+(q 1).v 1-2*B),sq_nonneg ((q 1).v 1-B),
      sq_nonneg ((q 2).v 1-B)]
  linarith only [mul_le_mul_of_nonneg_left he (density_pos a).le]

theorem plateau_reached (q : Cell) (w : Box a z d)
    (hn : norm2 a (centered B q) ≤ norm2 a (centered B (phase a D B α z d))) :
    link q = SlipLink.resistance kappa 1 := by
  have hs := slip_test (a:=a) B q
  rw [zero_shift D B α a z d] at hn
  have hu : ((q 0).v 1-(q 1).v 1)^2 ≤ 4*z^2 :=
    le_of_mul_le_mul_left (by linarith only [hs,hn]) (density_pos a)
  have hl : ((q 0).v 1-(q 1).v 1)^2 ≤ 1/2 := by
    linarith only [hu,slip_small w,pow_le_pow_left₀ (seed_bounds a).1.le (seed_bounds a).2.le 2]
  rw [link,coeff,clip,max_eq_left (min_le_of_right_le hl)]
  norm_num [kappa]

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.sameTemp
#print axioms Kasumi.BuriedFV.cell_ext
#print axioms Kasumi.BuriedFV.exact_temperature
#print axioms Kasumi.BuriedFV.energy_value
#print axioms Kasumi.BuriedFV.fixed_recovery
#print axioms Kasumi.BuriedFV.conserved_recovery
#print axioms Kasumi.BuriedFV.zero_shift
#print axioms Kasumi.BuriedFV.slip_test
#print axioms Kasumi.BuriedFV.plateau_reached
