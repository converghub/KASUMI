import medium_fb_model

/-! A steady, planar shock with bulk viscosity, viewed by a fluid
particle. Material time is measured from the centre of compression.
Units give upstream specific volume 1, pressure 1/2 and sound speed 1.
The gas has ratio of specific heats 2 and no thermal conduction. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock

def down (M : ℝ) := (M^2+2)/(3*M^2)
def vol (M κ t : ℝ) := down M + (1-down M)/(1+Real.exp ((M^2-1)/κ*t))
def traction (M v : ℝ) := 1/2 + M^2*(1-v)
def internalE (M v : ℝ) := 1/2 + (1-v)/2 + M^2*(1-v)^2/2
def adiabatic (M v : ℝ) := v*internalE M v
def gasP (M v : ℝ) := adiabatic M v / v^2
def residual (M v : ℝ) := 3*M^2/2 * (v-1) * (v-down M)
def slope (M κ t : ℝ) := residual M (vol M κ t) / κ

variable {M κ : ℝ}

theorem down_pos (hM : 1 < M) : 0 < down M := by
  have := one_pos.trans hM
  unfold down
  positivity

theorem down_lt (hM : 1 < M) : down M < 1 := by
  have := one_pos.trans hM
  exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)

theorem vol_bounds (hM : 1 < M) (κ t : ℝ) :
    down M < vol M κ t ∧ vol M κ t < 1 := by
  have hd := sub_pos.mpr (down_lt hM)
  have he := Real.exp_pos ((M^2-1)/κ*t)
  unfold vol
  exact ⟨lt_add_of_pos_right _ (by positivity),
    by linarith only [div_lt_self hd (lt_add_of_pos_right 1 he)]⟩

theorem vol_pos (hM : 1 < M) (κ t : ℝ) : 0 < vol M κ t :=
  (down_pos hM).trans (vol_bounds hM κ t).1

theorem slope_neg (hM : 1 < M) (hκ : 0 < κ) (t : ℝ) : slope M κ t < 0 := by
  obtain ⟨hd,hu⟩ := vol_bounds hM κ t
  have := one_pos.trans hM
  unfold slope residual
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hu))
      (sub_pos.mpr hd)) hκ

theorem vol_rate (hM : 1 < M) (hκ : 0 < κ) (t : ℝ) :
    HasDerivAt (vol M κ) (slope M κ t) t := by
  have h0 := one_pos.trans hM
  have h : M^2-1 = 3*M^2/2 * (1-down M) := by
    unfold down
    field_simp
    ring
  let a := (M^2-1)/κ
  have hn : 1 + Real.exp (a*t) ≠ 0 := by positivity
  have he := ((hasDerivAt_id' t).const_mul a).exp.const_add 1
  refine (((hasDerivAt_const t (1-down M)).div he hn).const_add (down M)).congr_deriv ?_
  unfold slope residual vol
  change (0*(1+Real.exp (a*t))-(1-down M)*(Real.exp (a*t)*(a*1))) /
    (1+Real.exp (a*t))^2 = 3*M^2/2 * (down M+(1-down M)/(1+Real.exp (a*t))-1) *
      (down M+(1-down M)/(1+Real.exp (a*t))-down M) / κ
  generalize hx : Real.exp (a*t) = x at *
  dsimp only [a]
  rw [h]
  field_simp
  ring

theorem residual_eq (hM : 1 < M) (v : ℝ) :
    residual M v = internalE M v - v * traction M v := by
  have := one_pos.trans hM
  unfold residual down internalE traction
  field_simp
  ring

theorem traction_eq (hM : 1 < M) (hκ : 0 < κ) (t : ℝ) :
    gasP M (vol M κ t) - κ * slope M κ t / vol M κ t = traction M (vol M κ t) := by
  have := vol_pos hM κ t
  unfold gasP adiabatic slope
  rw [residual_eq hM]
  field_simp
  ring

theorem internal_rate (M v : ℝ) :
    HasDerivAt (internalE M) (-traction M v) v := by
  have h := (hasDerivAt_id' v).const_sub 1
  refine (((h.div_const 2).const_add (1/2)).add
    (((h.pow 2).const_mul (M^2)).div_const 2)).congr_deriv ?_
  unfold traction
  ring

theorem adiabatic_rate (hM : 1 < M) (v : ℝ) :
    HasDerivAt (adiabatic M) (residual M v) v := by
  refine ((hasDerivAt_id' v).mul (internal_rate M v)).congr_deriv ?_
  rw [residual_eq hM]
  ring

theorem heating_rate (hM : 1 < M) (hκ : 0 < κ) (t : ℝ) :
    HasDerivAt (fun r => adiabatic M (vol M κ r)) (κ * slope M κ t ^ 2) t := by
  refine ((adiabatic_rate hM _).comp t (vol_rate hM hκ t)).congr_deriv ?_
  unfold slope
  field_simp
  ring

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.down_pos
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.down_lt
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.vol_bounds
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.vol_pos
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.slope_neg
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.vol_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.residual_eq
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.traction_eq
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.internal_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.adiabatic_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.heating_rate
