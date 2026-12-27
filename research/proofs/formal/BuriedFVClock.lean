import BuriedFVBox

/-! Dimensionless time increments. Backward Euler has no such step restriction. The explicit predictor is used for scale at most one. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

def scale (a : Range) (t : ℝ) := kappa*t/density a
def nx (a : Range) (t : ℝ) := 2*t/density a

structure Safe (a : Range) (h : ℝ) : Prop where
  nonneg : 0 ≤ h
  limited : scale a h ≤ 1

variable {a : Range} {t : ℝ}

theorem paid (a : Range) (t : ℝ) : density a*scale a t = kappa*t :=
  mul_div_cancel₀ _ (density_pos a).ne'
theorem heat_clock (a : Range) (t : ℝ) : density a*nx a t = 2*t :=
  mul_div_cancel₀ _ (density_pos a).ne'
theorem scale_add (a : Range) (u v : ℝ) : scale a (u+v) = scale a u+scale a v := by
  unfold scale
  ring
theorem nx_add (a : Range) (u v : ℝ) : nx a (u+v) = nx a u+nx a v := by
  unfold nx
  ring
theorem scale_nonneg (a : Range) (ht : 0 ≤ t) : 0 ≤ scale a t :=
  div_nonneg (mul_nonneg kappa_pos.le ht) (density_pos a).le
theorem scale_pos (a : Range) (ht : 0 < t) : 0 < scale a t :=
  div_pos (mul_pos kappa_pos ht) (density_pos a)
theorem nx_nonneg (a : Range) (ht : 0 ≤ t) : 0 ≤ nx a t :=
  div_nonneg (mul_nonneg (by norm_num) ht) (density_pos a).le
theorem nx_pos (a : Range) (ht : 0 < t) : 0 < nx a t :=
  div_pos (mul_pos (by norm_num) ht) (density_pos a)
theorem nx_ratio (a : Range) (ht : 0 ≤ t) : 3*nx a t ≤ scale a t := by
  unfold nx scale
  rw [←mul_div_assoc,←mul_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [kappa_bounds.1]) ht) (density_pos a).le

theorem window_clock (ht : t ∈ Icc 0 (window a)) : scale a t < 1/14 := by
  apply (div_lt_iff₀ (density_pos a)).mpr
  have h := mul_le_mul_of_nonneg_right kappa_bounds.2.le ht.1
  linarith only [h,ht.2,window_lt a,density_gt a]

theorem safe (ht : t ∈ Icc 0 (window a)) : Safe a t :=
  ⟨ht.1,(window_clock ht).le.trans (by norm_num)⟩

theorem scale_prop (a : Range) : kappa/density a < 4 := by
  apply (div_lt_iff₀ (density_pos a)).mpr
  linarith only [kappa_bounds.2,density_gt a]

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.paid
#print axioms Kasumi.BuriedFV.heat_clock
#print axioms Kasumi.BuriedFV.scale_add
#print axioms Kasumi.BuriedFV.nx_add
#print axioms Kasumi.BuriedFV.scale_nonneg
#print axioms Kasumi.BuriedFV.scale_pos
#print axioms Kasumi.BuriedFV.nx_nonneg
#print axioms Kasumi.BuriedFV.nx_pos
#print axioms Kasumi.BuriedFV.nx_ratio
#print axioms Kasumi.BuriedFV.window_clock
#print axioms Kasumi.BuriedFV.safe
#print axioms Kasumi.BuriedFV.scale_prop
