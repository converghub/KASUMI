import BuriedFVData

/-! One invariant region for projected, continuous and discrete states. The pressure floor in the total definition never activates there. -/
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

structure Box (a : Range) (z d : ℝ) : Prop where
  nonneg : 0 ≤ z
  small : z ≤ seed a
  floor : 3*z^2 ≤ d
  budget : d+z^2/2 ≤ seed a/2

theorem initial (a : Range) : Box a (seed a) (spread a) := by
  obtain ⟨h0,h1⟩ := seed_bounds a
  refine ⟨h0.le,le_rfl,?_,?_⟩ <;> unfold spread <;> nlinarith

theorem spread_pos (a : Range) : 0 < spread a :=
  lt_of_lt_of_le (by have hw := (seed_bounds a).1; positivity) (initial a).floor

variable (w : Box a z d)
include w
theorem thermal_order : 0 ≤ d :=
  le_trans (by positivity) w.floor

theorem slip_small : z^2 ≤ seed a^2 :=
  pow_le_pow_left₀ w.nonneg w.small _

theorem spread_cap : d ≤ seed a/2 := by
  linarith only [w.budget,sq_nonneg z]

theorem mid_floor : cold a α ≤ mean a α z-d/2 := by
  unfold mean spread
  linarith only [w.budget]

theorem temp_floor (i : I) : cold a α ≤ temp a α z d i := by
  unfold temp
  linarith only [mid_floor α w,mul_nonneg (sq_nonneg (s i)) (thermal_order w)]

theorem temp_gt (i : I) : 1/2 < temp a α z d i :=
  (cold_gt a α).trans_le (temp_floor α w i)

theorem temp_pos (i : I) : 0 < temp a α z d i :=
  lt_trans (by norm_num) (temp_gt α w i)

theorem same_law : coeff z = kappa := plateau w.nonneg w.small

omit w
def projected (a : Range) (t : ℝ) := seed a*amp t
def projectedGap (a : Range) (t : ℝ) := spread a*(1-8*t)

theorem projection_box (ht : t ∈ Icc 0 (window a)) :
    Box a (projected a t) (projectedGap a t) := by
  have hp : 1-8*t ≤ 1 := by linarith only [ht.1]
  have hm := (positive_amp ht).1
  have hz : amp t ≤ 1 := by nlinarith only [square_amp ht,hp]
  have hv := initial a
  unfold projected projectedGap
  refine ⟨mul_nonneg hv.nonneg (positive_amp ht).2.le,
    mul_le_of_le_one_right hv.nonneg hz,?_,?_⟩
  · rw [mul_pow,square_amp ht,←mul_assoc]
    exact mul_le_mul_of_nonneg_right hv.floor hm.le
  rw [mul_pow,square_amp ht]
  linarith only [mul_le_mul_of_nonneg_right hv.budget hm.le,
    mul_le_of_le_one_right (half_pos (seed_bounds a).1).le hp]

theorem projection_mean (ht : t ∈ Icc 0 (window a)) (i : I) :
    temp a α (projected a t) (projectedGap a t) i =
      cold a α + 2*t*seed a + (s i)^2*spread a*(1-8*t) := by
  unfold temp mean projected projectedGap spread
  rw [mul_pow,square_amp ht]
  ring

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.initial
#print axioms Kasumi.BuriedFV.spread_pos
#print axioms Kasumi.BuriedFV.thermal_order
#print axioms Kasumi.BuriedFV.slip_small
#print axioms Kasumi.BuriedFV.spread_cap
#print axioms Kasumi.BuriedFV.mid_floor
#print axioms Kasumi.BuriedFV.temp_floor
#print axioms Kasumi.BuriedFV.temp_gt
#print axioms Kasumi.BuriedFV.temp_pos
#print axioms Kasumi.BuriedFV.same_law
#print axioms Kasumi.BuriedFV.projection_box
#print axioms Kasumi.BuriedFV.projection_mean
