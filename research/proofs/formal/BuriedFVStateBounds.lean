import BuriedFVCorrector

/-! One-sided error enclosures for both coordinates and the corrected heating. -/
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

structure ModeBound (u x y err : ℝ) : Prop where
  pos : 0 ≤ x
  lower : x ≤ y
  upper : y ≤ u
  radius : y-x ≤ u*err
  square : y^2-x^2 ≤ 2*u^2*err

theorem mode_bound {u x y e : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x)
    (hy : x ≤ y) (hv : y ≤ 1) (he : y-x ≤ e) :
    ModeBound u (u*x) (u*y) e := by
  refine ⟨mul_nonneg hu hx,mul_le_mul_of_nonneg_left hy hu,
    mul_le_of_le_one_right hu hv,?_,?_⟩
  · rw [←mul_sub]
    exact mul_le_mul_of_nonneg_left he hu
  have hq := mul_le_mul_of_nonneg_left (add_le_add (hy.trans hv) hv) (sub_nonneg.mpr hy)
  have hp : y^2-x^2 ≤ 2*e := by linarith only [he,hq]
  linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg u)]

variable (n : ℕ) (w : Schedule a H)
include w
theorem z_bound (hz : 0 ≤ z) :
    ModeBound z (rationalZ n a z H) (continuousZ a z H.sum) (radius n a slipRate H) := by
  have hv := approx_valid w slip_level n
  have hl := hv.lower
  have he := hv.error
  rw [slip_arg] at hl he
  exact mode_bound hz hv.pos.le hl
    (exp_le_one_iff.mpr (neg_nonpos.mpr (scale_nonneg _ (allowed_time w).1))) he

theorem d_bound (hd : 0 ≤ d) :
    ModeBound d (rationalD n a d H) (continuousD a d H.sum) (radius n a gapRate H) := by
  have hv := approx_valid w gap_level n
  have hl := hv.lower
  have he := hv.error
  rw [gap_arg] at hl he
  exact mode_bound hd hv.pos.le hl
    (exp_le_one_iff.mpr (neg_nonpos.mpr (nx_nonneg _ (allowed_time w).1))) he

theorem rational_heat_error :
    0 ≤ changeR n a H-changeExact a H.sum ∧
    changeR n a H-changeExact a H.sum ≤ 2*available a*radius n a slipRate H ∧
    2*available a*radius n a slipRate H ≤ available a*(1/14)^(n+1) := by
  have hz := z_bound n w (seed_bounds a).1.le
  refine ⟨sub_nonneg.mpr (heat_le a _ hz.pos hz.lower),?_,?_⟩
  · unfold changeR changeExact available heat
    linarith only [mul_le_mul_of_nonneg_left hz.square (density_pos a).le]
  have hp : 2*radius n a slipRate H ≤ (1/14)^(n+1) := by
    have hv := radius_bound w slip_level n
    rw [pow_succ] at hv ⊢
    unfold slipRate at hv ⊢
    linarith only [hv,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2/14)
      (by norm_num : (1:ℝ)/2/14 ≤ 1/14) n]
  linarith only [mul_le_mul_of_nonneg_left hp (available_pos a).le]

theorem rational_tol {η : ℝ} (hη : 0 < η) :
    |changeR (depth a η) a H - changeExact a H.sum| < η := by
  obtain ⟨h1,h2,h3⟩ := rational_heat_error (depth a η) w
  rw [abs_of_nonneg h1]
  exact (h2.trans h3).trans_lt (enough a hη)

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.mode_bound
#print axioms Kasumi.BuriedFV.z_bound
#print axioms Kasumi.BuriedFV.d_bound
#print axioms Kasumi.BuriedFV.rational_heat_error
#print axioms Kasumi.BuriedFV.rational_tol
