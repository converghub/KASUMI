import BuriedFVDiscrete
import BuriedFVExact

/-! Each accepted step decreases both slip and temperature contrast. The initial temperature contrast is large enough that even the positive correction in backward Euler cannot reverse this ordering. -/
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

structure Advance (a : Range) (z d x y : ℝ) : Prop where
  input : Box a z d
  output : Box a x y
  velocity : x ≤ z
  contrast : y ≤ d

variable {x y u v h : ℝ}

theorem identity_move (w : Box a z d) : Advance a z d z d := ⟨w,w,le_rfl,le_rfl⟩
theorem next_move (e : Advance a z d x y) (f : Advance a x y u v) :
    Advance a z d u v := ⟨e.input,f.output,f.velocity.trans e.velocity,f.contrast.trans e.contrast⟩

theorem exact_move (w : Box a z d) (ht : 0 ≤ t) :
    Advance a z d (continuousZ a z t) (continuousD a d t) :=
  ⟨w,exact_box w ht,
    mul_le_of_le_one_right w.nonneg (exp_le_one_iff.mpr (neg_nonpos.mpr (scale_nonneg a ht))),
    mul_le_of_le_one_right (thermal_order w) (exp_le_one_iff.mpr (neg_nonpos.mpr (nx_nonneg a ht)))⟩

theorem projected_move (ht : t ∈ Icc 0 (window a)) :
    Advance a (seed a) (spread a) (projected a t) (projectedGap a t) :=
  ⟨initial a,projection_box ht,(projection_box ht).small,
    mul_le_of_le_one_right (spread_pos a).le (by linarith only [ht.1])⟩

theorem predict_move (w : Box a z d) (hh : Safe a h) :
    Advance a z d (predZ a z h) (predD a z d h) := by
  refine ⟨w,predictor_box hh w,(predictor_slip hh w.nonneg).2,?_⟩
  unfold predD
  linarith only [mul_nonneg (nx_nonneg a hh.nonneg) (thermal_order w),
    sq_nonneg (z-predZ a z h)]

theorem backward_move (w : Box a z d) (hh : 0 ≤ h) :
    Advance a z d (backZ a z h) (backD a z d h) := by
  obtain ⟨hz,hl⟩ := backward_slip hh a w.nonneg
  refine ⟨w,backward_box hh w,hl,?_⟩
  have hx := nx_nonneg a hh
  have hs : (z-backZ a z h)^2 ≤ scale a h*z^2 := by
    have hm : z-backZ a z h ≤ scale a h*z := by
      linarith only [solve_slip hh a z,mul_le_mul_of_nonneg_left hl (scale_nonneg a hh)]
    linarith only [mul_le_mul_of_nonneg_right hm w.nonneg,
      mul_nonneg hz (sub_nonneg.mpr hl)]
  have hn : scale a h ≤ 4*nx a h := by
    unfold nx scale
    rw [←mul_div_assoc,←mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [kappa_bounds.2]) hh) (density_pos a).le
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+nx a h)
  rw [solve_spread hh a z d]
  linarith only [hs,mul_le_mul_of_nonneg_right hn (sq_nonneg z),
    mul_le_mul_of_nonneg_left w.floor hx,mul_nonneg hx (sq_nonneg z)]

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.identity_move
#print axioms Kasumi.BuriedFV.next_move
#print axioms Kasumi.BuriedFV.exact_move
#print axioms Kasumi.BuriedFV.projected_move
#print axioms Kasumi.BuriedFV.predict_move
#print axioms Kasumi.BuriedFV.backward_move
