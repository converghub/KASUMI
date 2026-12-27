import BuriedFVTangent
import BuriedFVClock

/-! Global-in-time admissible trajectory of the spatially discrete system, from any state in the invariant region. -/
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

def continuousZ (a : Range) (z t : ℝ) := z*exp (-scale a t)
def continuousD (a : Range) (d t : ℝ) := d*exp (-nx a t)
def solution (a : Range) (D α z d t : ℝ) :=
  row a D α (continuousZ a z t) (continuousD a d t)

theorem exact_zero (a : Range) (z d : ℝ) :
    solution a D α z d 0 = row a D α z d := by
  simp [solution,continuousZ,continuousD,scale,nx]

theorem exact_resume (a : Range) (z d t u : ℝ) :
    solution a D α z d (t+u) =
    solution a D α (continuousZ a z t) (continuousD a d t) u := by
  simp [solution,continuousZ,continuousD,scale_add,nx_add,neg_add,exp_add,mul_assoc,mul_comm,mul_left_comm]

theorem exact_box (w : Box a z d) (ht : 0 ≤ t) :
    Box a (continuousZ a z t) (continuousD a d t) := by
  have he := exp_pos (-scale a t)
  have hc := exp_pos (-nx a t)
  have hf := exp_le_one_iff.mpr (neg_nonpos.mpr (scale_nonneg a ht))
  have hg := exp_le_one_iff.mpr (neg_nonpos.mpr (nx_nonneg a ht))
  have hz := mul_le_of_le_one_right w.nonneg hf
  have hn := mul_nonneg w.nonneg he.le
  have hv : exp (-scale a t)^2 ≤ exp (-nx a t) := by
    rw [sq,←exp_add]
    exact exp_le_exp.mpr (by linarith only [nx_ratio a ht,nx_nonneg a ht])
  refine ⟨hn,hz.trans w.small,?_,?_⟩
  · rw [continuousZ,continuousD,mul_pow,←mul_assoc]
    exact mul_le_mul w.floor hv (sq_nonneg _) (thermal_order w)
  unfold continuousZ continuousD
  linarith only [w.budget,pow_le_pow_left₀ hn hz 2,
    mul_le_of_le_one_right (thermal_order w) hg]

theorem exact_tangent (w : Box a z d) (ht : 0 ≤ t) :
    Tangent a (continuousZ a z) (continuousD a d) t
      (z*(exp (-scale a t)*(-(kappa/density a))))
      (d*(exp (-nx a t)*(-(2/density a)))) := by
  refine ⟨exact_box w ht,?_,?_,?_,?_⟩
  · simpa [continuousZ,scale] using
      ((((hasDerivAt_id' t).const_mul kappa).div_const (density a)).neg.exp).const_mul z
  · simpa [continuousD,nx] using
      ((((hasDerivAt_id' t).const_mul 2).div_const (density a)).neg.exp).const_mul d
  · unfold continuousZ
    have hρ := density_pos a
    field_simp
    ring
  unfold continuousD
  have hρ := density_pos a
  field_simp
  ring

theorem exact_evolution (w : Box a z d) (ht : 0 ≤ t) :
    Evolution D L hL (solution a D α z d) t :=
  solve_evolution D α L hL (exact_tangent w ht)

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.exact_zero
#print axioms Kasumi.BuriedFV.exact_resume
#print axioms Kasumi.BuriedFV.exact_box
#print axioms Kasumi.BuriedFV.exact_tangent
#print axioms Kasumi.BuriedFV.exact_evolution
