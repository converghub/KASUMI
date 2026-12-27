import BuriedFVLocalBound

/-! Positive coefficients for a correction of the explicit-times-implicit decay. Its normalized ODE residual has exactly three trailing terms. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

def c : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | n+3 => ((n+1:ℝ)*c (n+1)+2*c n)/(n+3:ℝ)

def poly : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1, x => poly n x + c (n+1)*x^(n+1)

def slopeP : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, x => slopeP n x+c (n+1)*(n+1:ℝ)*x^n

def debt (n : ℕ) (x : ℝ) :=
  (n+1:ℝ)*c (n+1)*x^n + (n+2:ℝ)*c (n+2)*x^(n+1)+2*c n*x^(n+2)

theorem c_recur (n : ℕ) :
    (n+3:ℝ)*c (n+3) = (n+1:ℝ)*c (n+1)+2*c n := by
  rw [c]
  exact mul_div_cancel₀ _ (by positivity)

theorem c_bounds (n : ℕ) : 0 ≤ c n ∧ c n ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => norm_num [c]
    | 1 => norm_num [c]
    | 2 => norm_num [c]
    | k+3 =>
      obtain ⟨h0,h1⟩ := ih k (by omega)
      obtain ⟨h2,h3⟩ := ih (k+1) (by omega)
      rw [c]
      refine ⟨by positivity,(div_le_one (by positivity : 0 < (k:ℝ)+3)).mpr ?_⟩
      linarith only [h1,mul_le_mul_of_nonneg_left h3 (show 0 ≤ (k:ℝ)+1 by positivity)]

theorem first_terms (x : ℝ) : poly 5 x = 1 + localPoly x := by
  norm_num [c,poly,localPoly]
  ring

theorem at_start (n : ℕ) : poly n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [poly,ih]

theorem slope_poly (n : ℕ) (x : ℝ) : HasDerivAt (poly n) (slopeP n x) x := by
  induction n with
  | zero => exact hasDerivAt_const x 1
  | succ n ih =>
    convert ih.add (((hasDerivAt_id' x).pow (n+1)).const_mul (c (n+1))) using 1
    simp only [slopeP,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_one,mul_assoc]

theorem poly_residual (n : ℕ) (x : ℝ) :
    (1-x^2)*slopeP n x-2*x^2*poly n x = -debt n x := by
  induction n with
  | zero => norm_num [poly,c,slopeP,debt]
  | succ n ih =>
    rw [poly,slopeP]
    unfold debt at ih ⊢
    push_cast
    simp only [pow_succ] at ih ⊢
    linear_combination ih + x^n*x*x*c_recur n

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.c_recur
#print axioms Kasumi.BuriedFV.c_bounds
#print axioms Kasumi.BuriedFV.first_terms
#print axioms Kasumi.BuriedFV.at_start
#print axioms Kasumi.BuriedFV.slope_poly
#print axioms Kasumi.BuriedFV.poly_residual
