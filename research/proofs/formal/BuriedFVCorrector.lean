import BuriedFVWeights

/-! A conservative rational approximation of the full homogeneous row state. -/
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
open Method
variable {H : List ℝ} {h : ℝ} {m : Method}

def slipRate : ℝ := 1/2
def gapRate : ℝ := 17/128
def rationalZ (n : ℕ) (a : Range) (z : ℝ) (H : List ℝ) := z*approx n a slipRate H
def rationalD (n : ℕ) (a : Range) (d : ℝ) (H : List ℝ) := d*approx n a gapRate H
def corrected (n : ℕ) (a : Range) (D α z d : ℝ) (H : List ℝ) :=
  row a D α (rationalZ n a z H) (rationalD n a d H)
def changeR (n : ℕ) (a : Range) (H : List ℝ) := heat a (seed a) (rationalZ n a (seed a) H)

theorem slip_level : slipRate ∈ Icc (0:ℝ) 1 := by norm_num [slipRate]
theorem gap_level : gapRate ∈ Icc (0:ℝ) 1 := by norm_num [gapRate]
theorem slip_arg (a : Range) (t : ℝ) : 2*slipRate*scale a t = scale a t :=
  by norm_num [slipRate]
theorem gap_arg (a : Range) (t : ℝ) : 2*gapRate*scale a t = nx a t :=
  by unfold gapRate scale nx kappa; ring

variable (n : ℕ)
theorem rational_start (a : Range) (z d : ℝ) :
    corrected n a D α z d [] = row a D α z d :=
  by simp [corrected,rationalZ,rationalD,approx,mult,clocks,increments]

theorem rational_march (a : Range) (z d : ℝ) (H J : List ℝ) :
    corrected n a D α z d (H++J) =
      corrected n a D α (rationalZ n a z H) (rationalD n a d H) J :=
  by simp only [corrected,rationalZ,rationalD,append_approx,mul_assoc]

theorem exp_compare (ht : t ∈ Icc 0 (window a)) :
    exp (-scale a t)^2 ≤ 1-nx a t := by
  have hs := scale_nonneg a ht.1
  have hv : 0 ≤ 1-nx a t := by
    linarith only [nx_ratio a ht.1,window_clock ht]
  rw [sq,←exp_add,←neg_add,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hv)
  linarith only [mul_le_mul_of_nonneg_left (nx_ratio a ht.1) hs,
    mul_le_mul_of_nonneg_left (window_clock ht).le hs,nx_ratio a ht.1,hs]

variable (w : Schedule a H)
include w
theorem factor_order : approx n a slipRate H ^ 2 ≤ approx n a gapRate H := by
  have he := (approx_valid w slip_level n).lower
  have hd := (approx_valid w gap_level n).linear
  rw [slip_arg] at he
  rw [gap_arg] at hd
  exact (pow_le_pow_left₀ (approx_valid w slip_level n).pos.le he 2).trans
    ((exp_compare (allowed_time w)).trans hd)

theorem corrected_move (e : Box a z d) :
    Advance a z d (rationalZ n a z H) (rationalD n a d H) := by
  have hz := approx_valid w slip_level n
  have hd := approx_valid w gap_level n
  have hs := mul_nonneg e.nonneg hz.pos.le
  have hu := mul_le_of_le_one_right e.nonneg hz.bound
  have hv := mul_le_of_le_one_right (thermal_order e) hd.bound
  unfold rationalZ rationalD
  refine ⟨e,⟨hs,hu.trans e.small,?_,?_⟩,hu,hv⟩
  · rw [mul_pow,←mul_assoc]
    exact mul_le_mul e.floor (factor_order n w) (sq_nonneg _) (thermal_order e)
  linarith only [hv,e.budget,pow_le_pow_left₀ hs hu 2]

theorem corrected_balance :
    Balances a L hL (start a D B α) (corrected n a D α (seed a) (spread a) H B)
      (changeR n a H) :=
  conservative D B α L hL (corrected_move n w (initial a))

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.slip_level
#print axioms Kasumi.BuriedFV.gap_level
#print axioms Kasumi.BuriedFV.slip_arg
#print axioms Kasumi.BuriedFV.gap_arg
#print axioms Kasumi.BuriedFV.rational_start
#print axioms Kasumi.BuriedFV.rational_march
#print axioms Kasumi.BuriedFV.exp_compare
#print axioms Kasumi.BuriedFV.factor_order
#print axioms Kasumi.BuriedFV.corrected_move
#print axioms Kasumi.BuriedFV.corrected_balance
