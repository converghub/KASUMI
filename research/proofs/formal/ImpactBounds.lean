import ImpactLoad

/-! Pressure uncertainty can be propagated to the heat without taking
differences of nearly equal large internal energies in a reference solution. -/
noncomputable section
namespace Kasumi.Impact
open Real ShockEntropy Set

variable (a : Fluid) {x y : ℝ}

namespace Fluid

theorem s_le (h : x ≤ y) : a.s x ≤ a.s y := by
  rw [s,s,←a.load_Z,←a.load_Z]
  exact div_le_div_of_nonneg_right (a.load.Z_mono h) a.density.le

theorem τ_lt (h : x < y) : a.τ x < a.τ y :=
  div_lt_div_of_pos_right (add_lt_add_left h _) a.P_pos

theorem σ_lt (hx : 0 ≤ x) (h : x < y) : a.σ x < a.σ y :=
  ShockEntropy.strict a.g.exponent (a.τ_ge hx) (a.τ_lt h)

theorem σ_nonneg (hx : 0 ≤ x) : 0 ≤ a.σ x := by
  rcases hx.eq_or_lt with rfl|hx
  · simp only [σ,τ,add_zero,div_self a.P_pos.ne',ShockEntropy.one a.g.exponent,le_refl]
  exact (a.σ_pos hx).le

theorem level_eq (x : ℝ) :
    a.level x = ((a.P+x)/a.K x) * (a.K x-x) := by
  rw [level,r,div_div_eq_mul_div]
  ring

theorem level_pos (hx : 0 ≤ x) : 0 < a.level x :=
  div_pos (add_pos_of_pos_of_nonneg a.P_pos hx) (a.r_pos hx)

theorem level_le (hx : 0 ≤ x) (h : x ≤ y) : a.level x ≤ a.level y := by
  have hy := hx.trans h
  rw [a.level_eq x,a.level_eq y]
  refine mul_le_mul ?_ ?_ (sub_pos.mpr (a.K_gt hx)).le
    (div_pos (add_pos_of_pos_of_nonneg a.P_pos hy) (a.K_pos hy)).le
  · rw [div_le_div_iff₀ (a.K_pos hx) (a.K_pos hy)]
    unfold K A B
    have m := mul_nonneg (mul_pos a.P_pos (sub_pos.mpr a.g.exponent)).le (sub_nonneg.mpr h)
    linarith only [m]
  · unfold K
    nlinarith [a.B_gt]

theorem scale_le (hx : 0 ≤ x) (h : x ≤ y) : a.scale x ≤ a.scale y :=
  div_le_div_of_nonneg_right (mul_le_mul (a.s_le h) (a.level_le hx h)
    (a.level_pos hx).le (a.s_pos (hx.trans h)).le) (sub_pos.mpr a.g.exponent).le

theorem heat_strict : StrictMonoOn a.heat (Ici 0) := by
  intro x hx y _ h
  have e : 1 - exp (-a.σ x) < 1 - exp (-a.σ y) :=
    sub_lt_sub_left (exp_lt_exp.mpr (neg_lt_neg (a.σ_lt hx h))) _
  have p : 0 ≤ 1 - exp (-a.σ x) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (a.σ_nonneg hx)))
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (a.scale_le hx h.le) p)
    (mul_lt_mul_of_pos_left e (a.scale_pos ((show 0 ≤ x from hx).trans h.le)))

def floorE (x : ℝ) := coeff a.g.γ (a.τ x) * cube (a.τ x)
def ceilE (x : ℝ) := coeff a.g.γ 1 * cube (a.τ x)

theorem entropy_bounds (hx : 0 ≤ x) :
    0 ≤ a.floorE x ∧ a.floorE x ≤ a.σ x ∧ a.σ x ≤ a.ceilE x := by
  have h := cubic a.g.exponent (le_refl 1) (a.τ_ge hx)
  have ht := sub_nonneg.mpr (a.τ_ge hx)
  have t : cube 1 = 0 := by norm_num [cube]
  rw [one a.g.exponent,t,sub_zero,sub_zero] at h
  exact ⟨mul_nonneg (coeff_pos a.g.exponent (a.τ_ge hx)).le
    (div_nonneg (pow_nonneg ht _) (by norm_num)),h⟩

theorem cubic_enclosure (hx : 0 ≤ x) :
    a.scale x * (a.floorE x / (1 + a.floorE x)) ≤ a.heat x ∧
    a.heat x ≤ a.scale x * min 1 (a.ceilE x) := by
  obtain ⟨hp,hl,hu⟩ := a.entropy_bounds hx
  refine ⟨mul_le_mul_of_nonneg_left ?_ (a.scale_pos hx).le,
    mul_le_mul_of_nonneg_left (le_min (sub_le_self _ (exp_pos _).le) ?_) (a.scale_pos hx).le⟩
  · rw [exp_neg,le_sub_comm]
    have h : 1 + a.floorE x ≤ exp (a.σ x) := by linarith [add_one_le_exp (a.σ x)]
    have t : 1 - a.floorE x / (1 + a.floorE x) = (1 + a.floorE x)⁻¹ := by
      have : 0 < 1 + a.floorE x := by positivity
      field_simp
    rw [t]
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) h
  · linarith only [hu,add_one_le_exp (-a.σ x)]

end Fluid

end Kasumi.Impact
#print axioms Kasumi.Impact.Fluid.s_le
#print axioms Kasumi.Impact.Fluid.τ_lt
#print axioms Kasumi.Impact.Fluid.σ_lt
#print axioms Kasumi.Impact.Fluid.σ_nonneg
#print axioms Kasumi.Impact.Fluid.level_eq
#print axioms Kasumi.Impact.Fluid.level_pos
#print axioms Kasumi.Impact.Fluid.level_le
#print axioms Kasumi.Impact.Fluid.scale_le
#print axioms Kasumi.Impact.Fluid.heat_strict
#print axioms Kasumi.Impact.Fluid.entropy_bounds
#print axioms Kasumi.Impact.Fluid.cubic_enclosure
