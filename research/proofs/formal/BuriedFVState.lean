import BuriedFVBox

/-! Admissible conservative state with the given stiffened-gas offsets. The lower cutoff only makes the state function total outside its invariant region. -/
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

def phase (a : Range) (D B α z d : ℝ) (i : I) : State V where
  ρ := j i*density a
  p := j i*density a * max (1/2) (temp a α z d i)
  v := flow D B z i
  density := mul_pos (SlipShock.j_pos i) (density_pos a)
  pressure := mul_pos (mul_pos (SlipShock.j_pos i) (density_pos a))
    (lt_max_of_lt_left (by norm_num))

def energy (a : Range) (D B α z d : ℝ) (L : I → ℝ) (i : I) :=
  j i*density a * (temp a α z d i + (D^2+(B+s i*z)^2)/2) + L i

theorem unclip (w : Box a z d) (i : I) :
    (phase a D B α z d i).p = j i*density a*temp a α z d i := by
  simp only [phase,max_eq_right (temp_gt α w i).le]

theorem internal (w : Box a z d) (i : I) :
    FrontHeat.U (g L hL i) (phase a D B α z d i) =
    j i*density a*temp a α z d i+L i := by
  rw [FrontHeat.U,unclip D B α w i]
  norm_num [g]

theorem total (w : Box a z d) (i : I) :
    FrontHeat.E (g L hL i) (phase a D B α z d i) = energy a D B α z d L i := by
  rw [FrontHeat.E,internal D B α L hL w]
  simp [phase,flow,Fin.sum_univ_three,energy]
  ring

theorem temperature (w : Box a z d) (i : I) :
    EulerRay.temp (g L hL) (phase a D B α z d) i = temp a α z d i := by
  have hj := SlipShock.j_pos i
  have hρ := density_pos a
  rw [EulerRay.temp,unclip D B α w]
  norm_num [g,phase]
  field_simp

def start (a : Range) (D B α : ℝ) := phase a D B α (seed a) (spread a)
def shadow (a : Range) (D B α t : ℝ) := phase a D B α (projected a t) (projectedGap a t)

theorem shadow_zero (a : Range) : shadow a D B α 0 = start a D B α := by
  simp [shadow,start,projected,projectedGap,amp]

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.unclip
#print axioms Kasumi.BuriedFV.internal
#print axioms Kasumi.BuriedFV.total
#print axioms Kasumi.BuriedFV.temperature
#print axioms Kasumi.BuriedFV.shadow_zero
