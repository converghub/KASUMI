import BuriedFVKernel

/-! The computable relative correction starts at cubic order, with a fifth-order correction and a one-sided sixth-power remainder. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

theorem quadratic_bound (x : ℝ) (hx : 0 ≤ x) : decay x ≤ quadratic x := by
  refine compare hx (by norm_num [decay,quadratic]) decay_deriv quadratic_deriv ?_
  intro s _
  unfold decay
  linarith only [add_one_le_exp (-(2*s))]

theorem cubic_bound (x : ℝ) (hx : 0 ≤ x) : cubic x ≤ decay x := by
  refine compare hx (by norm_num [decay,quadratic,cubic]) cubic_deriv decay_deriv ?_
  intro s hs
  linarith only [quadratic_bound s hs]

theorem aux_bounds (x : ℝ) (hx : 0 ≤ x) : lowerAux x ≤ aux x ∧ aux x ≤ upperAux x := by
  constructor
  · refine compare hx (by norm_num [aux,decay,lowerAux,upperAux]) lowerAux_deriv aux_deriv ?_
    exact fun s hs => mul_le_mul_of_nonneg_left (cubic_bound s hs) (by positivity)
  refine compare hx (by norm_num [aux,decay,upperAux]) aux_deriv upperAux_deriv ?_
  exact fun s hs => mul_le_mul_of_nonneg_left (quadratic_bound s hs) (by positivity)

theorem defect_bounds (x : ℝ) (hx : 0 ≤ x) :
    lowerDefect x ≤ defect x ∧ defect x ≤ upperDefect x :=
  ⟨compare hx (by norm_num [lowerDefect,upperDefect,defect,decay])
    lowerDefect_deriv defect_deriv (fun s hs => (aux_bounds s hs).1),
   compare hx (by norm_num [upperDefect,defect,decay])
    defect_deriv upperDefect_deriv (fun s hs => (aux_bounds s hs).2)⟩

def pair (x : ℝ) := (1-x)/(1+x)
def correction (x : ℝ) := defect x/(1-x)
def localPoly (x : ℝ) := 2/3*x^3+2/5*x^5

variable {x : ℝ} (hx : 0 ≤ x) (hs : x ≤ 1/14)
include hx hs
theorem pair_pos : 0 < pair x :=
  div_pos (by linarith) (by positivity)

theorem paired_decay : decay x = pair x*(1+correction x) := by
  have hl : 0 < 1-x := by linarith
  unfold pair correction defect
  field_simp
  ring

theorem correction_lower : localPoly x ≤ correction x := by
  apply (le_div_iff₀ (by linarith only [hs] : 0 < 1-x)).mpr
  apply le_trans _ (defect_bounds x hx).1
  unfold localPoly lowerDefect upperDefect
  linarith only [show 0 ≤ x^6 by positivity]

theorem correction_nonneg : 0 ≤ correction x :=
  le_trans (by unfold localPoly; positivity) (correction_lower hx hs)

theorem correction_upper : correction x ≤ localPoly x + x^6/2 := by
  apply (div_le_iff₀ (by linarith only [hs] : 0 < 1-x)).mpr
  apply le_trans (defect_bounds x hx).2
  unfold upperDefect localPoly
  linarith only [mul_nonneg (show 0 ≤ x^6 by positivity)
    (show 0 ≤ 1/5-x by linarith only [hs])]

theorem correction_coarse : correction x ≤ 7/10*x^3 := by
  apply le_trans (correction_upper hx hs)
  unfold localPoly
  have hh : x^5 ≤ (1/14)^2*x^3 := by
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hs 2)
      (show 0 ≤ x^3 by positivity)]
  linarith only [hh,mul_le_mul_of_nonneg_right hs (show 0 ≤ x^5 by positivity),
    show 0 ≤ x^3 by positivity]

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.quadratic_bound
#print axioms Kasumi.BuriedFV.cubic_bound
#print axioms Kasumi.BuriedFV.aux_bounds
#print axioms Kasumi.BuriedFV.defect_bounds
#print axioms Kasumi.BuriedFV.pair_pos
#print axioms Kasumi.BuriedFV.paired_decay
#print axioms Kasumi.BuriedFV.correction_lower
#print axioms Kasumi.BuriedFV.correction_nonneg
#print axioms Kasumi.BuriedFV.correction_upper
#print axioms Kasumi.BuriedFV.correction_coarse
