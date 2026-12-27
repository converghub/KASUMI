import BuriedFVState

/-! Use the same constitutive law and the same heat exchange as in the continuous shock train. Work includes the mechanical power of interphase forces. -/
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

open PhaseDrag
open EulerRay (vel)
open PhaseAffine (dot)

abbrev Cell := I → State V
abbrev Row := ℝ → Cell
def row (a : Range) (D α z d : ℝ) : Row := fun B => phase a D B α z d

def push (q : Cell) (i : I) (k : V) := -force (vel q) (link q) i k
def power (q : Cell) (i : I) :=
  heat (vel q) (link q) i-lap mix (EulerRay.temp (g L hL) q) i-
  dot (q i).v (force (vel q) (link q) i)

def work (B z d : ℝ) (i : I) :=
  j i*(kappa*z^2/2-(2*(s i)^2-1)*d-(B+s i*z)*s i*kappa*z)

theorem force_row (i : I) :
    force (vel (phase a D B α z d)) (link (phase a D B α z d)) i =
    ![0,j i*(s i*coeff z*z),0] :=
  resistance (density_pos a) (by norm_num : (0:ℝ) < 1) D B z i

theorem heat_row (i : I) :
    heat (vel (phase a D B α z d)) (link (phase a D B α z d)) i =
    j i*coeff z*z^2/2 :=
  heat_share (density_pos a) (by norm_num : (0:ℝ) < 1) D B z i

theorem lap_row (i : I) :
    lap mix (temp a α z d) i = j i*(2*(s i)^2-1)*d := by
  fin_cases i <;> norm_num [lap,mix,temp,s,j,Fin.sum_univ_three] <;> ring

variable (w : Box a z d)
include w
theorem push_row (i : I) :
    push (phase a D B α z d) i = ![0,-(j i*(s i*kappa*z)),0] := by
  ext k
  rw [push,force_row,same_law w]
  fin_cases k <;> simp

theorem power_row (i : I) :
    power L hL (phase a D B α z d) i = work B z d i := by
  have ht := funext (temperature D B α L hL w)
  rw [power,heat_row,force_row,same_law w,ht,lap_row]
  simp [dot,phase,flow,Fin.sum_univ_three,work]
  ring

theorem actual_coefficient :
    link (phase a D B α z d) = SlipLink.resistance kappa 1 := by
  rw [←same_law w]
  exact fixed (density_pos a) (by norm_num : (0:ℝ)<1) D B z

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.force_row
#print axioms Kasumi.BuriedFV.heat_row
#print axioms Kasumi.BuriedFV.lap_row
#print axioms Kasumi.BuriedFV.push_row
#print axioms Kasumi.BuriedFV.power_row
#print axioms Kasumi.BuriedFV.actual_coefficient
