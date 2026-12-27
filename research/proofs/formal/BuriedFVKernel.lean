import BuriedFVClock

/-! A defect of the rational product (1−x)/(1+x) relative to the squared exact decay. The derivative chain avoids subtracting nearly equal exponentials in the certificate. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

def decay (x : ℝ) := exp (-(2*x))
def quadratic (x : ℝ) := 1-2*x+2*x^2
def cubic (x : ℝ) := quadratic x-4/3*x^3
def aux (x : ℝ) := 1-(1+2*x)*decay x
def upperAux (x : ℝ) := 2*x^2-8/3*x^3+2*x^4
def lowerAux (x : ℝ) := upperAux x-16/15*x^5
def defect (x : ℝ) := (1+x)*decay x-(1-x)
def upperDefect (x : ℝ) := (1-x)*(2/3*x^3)+2/5*x^5
def lowerDefect (x : ℝ) := upperDefect x-8/45*x^6

theorem compare {t : ℝ} (ht : 0 ≤ t) {f g f' g' : ℝ → ℝ}
    (h : f 0=g 0) (hf : ∀ s, HasDerivAt f (f' s) s) (hg : ∀ s, HasDerivAt g (g' s) s)
    (hr : ∀ s, 0 ≤ s → f' s ≤ g' s) : f t ≤ g t := by
  have he := PhaseODE.ordered (f:=fun s => g s-f s) (r:=fun s => g' s-f' s) ht
    (fun s _ => (hg s).sub (hf s)) (fun s hs => sub_nonneg.mpr (hr s hs.1))
  simpa only [h,sub_self,sub_nonneg] using he

variable (x : ℝ)
theorem decay_deriv : HasDerivAt decay (-2*decay x) x := by
  convert ((hasDerivAt_id' x).const_mul (2:ℝ)).neg.exp using 1
  unfold decay
  ring
theorem quadratic_deriv : HasDerivAt quadratic (-2+4*x) x := by
  have h := hasDerivAt_id' x
  convert ((h.const_mul (2:ℝ)).const_sub 1).add ((h.pow 2).const_mul 2) using 1
  norm_num
  ring
theorem cubic_deriv : HasDerivAt cubic (-2*quadratic x) x := by
  convert (quadratic_deriv x).sub (((hasDerivAt_id' x).pow 3).const_mul (4/3)) using 1
  norm_num [quadratic]
  ring
theorem aux_deriv : HasDerivAt aux (4*x*decay x) x := by
  convert ((((hasDerivAt_id' x).const_mul (2:ℝ)).const_add 1).mul
    (decay_deriv x)).const_sub 1 using 1
  ring
theorem upperAux_deriv : HasDerivAt upperAux (4*x*quadratic x) x := by
  have h := hasDerivAt_id' x
  convert (((h.pow 2).const_mul 2).sub ((h.pow 3).const_mul (8/3))).add
    ((h.pow 4).const_mul 2) using 1
  norm_num [quadratic]
  ring
theorem lowerAux_deriv : HasDerivAt lowerAux (4*x*cubic x) x := by
  convert (upperAux_deriv x).sub (((hasDerivAt_id' x).pow 5).const_mul (16/15)) using 1
  norm_num [cubic]
  ring
theorem defect_deriv : HasDerivAt defect (aux x) x := by
  have h := hasDerivAt_id' x
  convert ((h.const_add 1).mul (decay_deriv x)).sub (h.const_sub 1) using 1
  unfold aux
  ring
theorem upperDefect_deriv : HasDerivAt upperDefect (upperAux x) x := by
  have h := hasDerivAt_id' x
  convert ((h.const_sub 1).mul ((h.pow 3).const_mul (2/3))).add
    ((h.pow 5).const_mul (2/5)) using 1
  norm_num [upperAux]
  ring
theorem lowerDefect_deriv : HasDerivAt lowerDefect (lowerAux x) x := by
  convert (upperDefect_deriv x).sub (((hasDerivAt_id' x).pow 6).const_mul (8/45)) using 1
  norm_num [lowerAux]
  ring

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.compare
#print axioms Kasumi.BuriedFV.decay_deriv
#print axioms Kasumi.BuriedFV.quadratic_deriv
#print axioms Kasumi.BuriedFV.cubic_deriv
#print axioms Kasumi.BuriedFV.aux_deriv
#print axioms Kasumi.BuriedFV.upperAux_deriv
#print axioms Kasumi.BuriedFV.lowerAux_deriv
#print axioms Kasumi.BuriedFV.defect_deriv
#print axioms Kasumi.BuriedFV.upperDefect_deriv
#print axioms Kasumi.BuriedFV.lowerDefect_deriv
