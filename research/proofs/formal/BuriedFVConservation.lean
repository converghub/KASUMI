import BuriedFVCooling

/-! Mixture invariants, expressed through conservative variables. The heat increment is integrated over four units of volume. -/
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

def heatContent (q : Cell) := ∑ i, FrontHeat.U (g L hL i) (q i)
def increment (q r : Cell) := 4*(heatContent L hL r-heatContent L hL q)
def heat (a : Range) (z x : ℝ) := 4*density a*(z^2-x^2)
def entropy (a : Range) (q : Cell) := PhaseODE.entropy (weight a) (temperatureOf q)

structure Balances (a : Range) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
    (q r : Cell) (amount : ℝ) : Prop where
  mass : ∀ i, (r i).ρ=(q i).ρ
  momentum : ∀ k, (∑ i, momentum r i k)=(∑ i, momentum q i k)
  energy : (∑ i, totalE L hL r i)=(∑ i, totalE L hL q i)
  thermal : increment L hL q r = amount
  positive : 0 ≤ amount
  entropy : entropy a q ≤ entropy a r

theorem mean_velocity (a : Range) (z d : ℝ) (k : V) :
    (∑ i, momentum (phase a D B α z d) i k) =
    4*density a*(![D,B,0] : V → ℝ) k := by
  fin_cases k <;> simp [momentum,phase,flow,j,s,Fin.sum_univ_three] <;> ring

theorem mean_energy (w : Box a z d) :
    (∑ i, totalE L hL (phase a D B α z d) i) =
      4*density a*baseE a D B α + ∑ i, L i := by
  simp only [totalE,total D B α L hL w,linearE]
  norm_num [Fin.sum_univ_three,j,s,tilt]
  ring

theorem mean_heat (w : Box a z d) : heatContent L hL (phase a D B α z d) =
    4*density a*mean a α z + ∑ i, L i := by
  simp only [heatContent,internal D B α L hL w]
  norm_num [temp,Fin.sum_univ_three,j,s]
  ring

variable {x y : ℝ}
theorem thermal_gain (w : Box a z d) (r : Box a x y) :
    increment L hL (phase a D B α z d) (phase a D B α x y) =
      heat a z x := by
  rw [increment,mean_heat D B α L hL r,mean_heat D B α L hL w]
  unfold mean heat
  ring

theorem heat_add (a : Range) (z u x : ℝ) :
    heat a z u + heat a u x = heat a z x := by unfold heat; ring

theorem heat_le {u : ℝ} (a : Range) (z : ℝ) (hx : 0 ≤ x) (hu : x ≤ u) :
    heat a z u ≤ heat a z x :=
  mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_pow_left₀ hx hu 2) _)
    (mul_nonneg (by norm_num) (density_pos a).le)

theorem heat_lt {u : ℝ} (a : Range) (z : ℝ) (hx : 0 ≤ x) (hu : x < u) :
    heat a z u < heat a z x :=
  mul_lt_mul_of_pos_left (sub_lt_sub_left (pow_lt_pow_left₀ hu hx (by decide : 2 ≠ 0)) _)
    (mul_pos (by norm_num) (density_pos a))

theorem heat_nonneg (w : Advance a z d x y) : 0 ≤ heat a z x :=
  mul_nonneg (mul_nonneg (by norm_num) (density_pos a).le)
    (sub_nonneg.mpr (pow_le_pow_left₀ w.output.nonneg w.velocity 2))

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.mean_velocity
#print axioms Kasumi.BuriedFV.mean_energy
#print axioms Kasumi.BuriedFV.mean_heat
#print axioms Kasumi.BuriedFV.thermal_gain
#print axioms Kasumi.BuriedFV.heat_add
#print axioms Kasumi.BuriedFV.heat_le
#print axioms Kasumi.BuriedFV.heat_lt
#print axioms Kasumi.BuriedFV.heat_nonneg
