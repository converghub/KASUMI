import BuriedFVEquations

/-! An affine coordinate for each phase's total energy. Its discrete balance forces a signed quadratic correction in the temperature difference. -/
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

def mixed (z d : ℝ) := d+z^2/2
def tilt (i : I) := (s i)^2-1/2
def baseE (a : Range) (D B α : ℝ) :=
  cold a α + spread a / 2 + seed a^2/4 + (D^2+B^2)/2

theorem linearE (i : I) :
    energy a D B α z d L i =
      j i*density a*(baseE a D B α+s i*B*z+tilt i*mixed z d)+L i := by
  unfold energy temp mean mixed baseE tilt
  ring

theorem sourceE (i : I) :
    work B z d i = j i*(s i*B*(-kappa*z)+tilt i*(-2*d-kappa*z^2)) := by
  unfold work tilt
  ring

structure Reduced (a : Range) (h z d x y u v : ℝ) : Prop where
  slip : density a*(x-z) = h*(-kappa*u)
  energy : density a*(mixed x y-mixed z d) = h*(-2*v-kappa*u^2)

variable {h x y u v : ℝ}
theorem solve_step (w : Box a z d) (r : Box a x y) (e : Box a u v)
    (step : Reduced a h z d x y u v) :
    SourceStep L hL h (phase a D B α z d) (phase a D B α x y) (phase a D B α u v) := by
  refine ⟨fun _ => rfl,?_,?_⟩
  · intro i k
    rw [push_row D B α e]
    fin_cases k <;> simp [momentum,phase,flow]
    linear_combination j i*s i*step.slip
  intro i
  rw [totalE,totalE,total D B α L hL r,total D B α L hL w,power_row D B α L hL e,
    linearE,linearE,sourceE]
  linear_combination j i*s i*B*step.slip + j i*tilt i*step.energy

theorem solve_row (w : Box a z d) (r : Box a x y) (e : Box a u v)
    (step : Reduced a h z d x y u v) :
    FVStep D L hL h (row a D α z d) (row a D α x y) (row a D α u v) :=
  advance D L hL (contacts D α L hL) fun B => solve_step D B α L hL w r e step

theorem source_delta (step : Reduced a h z d x y u v) :
    density a*(y-d) = -2*h*v + density a*(x-z)*(u-(x+z)/2) := by
  have hs := step.energy
  unfold mixed at hs
  linear_combination hs-u*step.slip

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.linearE
#print axioms Kasumi.BuriedFV.sourceE
#print axioms Kasumi.BuriedFV.solve_step
#print axioms Kasumi.BuriedFV.solve_row
#print axioms Kasumi.BuriedFV.source_delta
