import ImpactFluxLaw

/-! Kinetic form of the correction. Only the upstream density, exponent and normal velocity decrease enter the cubic predictor. The velocity jump, pressure rise and compression order the corrections identically. -/
noncomputable section
namespace Kasumi.Impact.CubicFlux
open Real Set Filter Shape
open scoped Topology

variable {g r t x y : ℝ}

variable (a : Fluid) {d : ℝ}


def baseline (g ρ u : ℝ) := (g+1)*ρ*u^3/12

theorem velocity_cube (hd : 0 ≤ d) :
    predictor a d = baseline a.g.γ a.ρ (a.v d) := by
  have hz := a.Z_pos hd
  have hk := a.K_pos hd
  rw [predictor,baseline,Fluid.v,div_pow,pow_succ (a.Z d) 2,a.Z_sq hd]
  have hr := a.density
  field_simp
  ring

theorem velocity_square (hd : 0 ≤ d) :
    (a.v d)^2 = d^2/(a.ρ*a.K d) := by
  rw [Fluid.v,div_pow,a.Z_sq hd]

theorem jump_order : StrictMonoOn a.v (Ici 0) := by
  intro x hx y hy h
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have hu := hx.trans_lt h
  have hρ := a.density
  have hv : 0 ≤ a.v x := div_nonneg hx (a.Z_pos hx).le
  rw [←sq_lt_sq₀ hv (a.v_pos hu).le,velocity_square a hx,velocity_square a hy,
    div_lt_div_iff₀ (mul_pos hρ (a.K_pos hx)) (mul_pos hρ (a.K_pos hy)),
    Fluid.K,Fluid.K]
  have hp := mul_pos (mul_pos hρ a.A_pos) (sub_pos.mpr (sq_lt_sq₀ hx hy |>.mpr h))
  have hh := mul_nonneg (mul_nonneg (mul_pos hρ a.B_pos).le hx) (mul_pos hu (sub_pos.mpr h)).le
  linarith only [hp,hh]

theorem velocity_law (hd : 0 < d) :
    a.heat d ∈ Ioo (baseline a.g.γ a.ρ (a.v d)) (3*baseline a.g.γ a.ρ (a.v d)) := by
  rw [←velocity_cube a hd.le]
  exact sandwich a hd

end Kasumi.Impact.CubicFlux
#print axioms Kasumi.Impact.CubicFlux.velocity_cube
#print axioms Kasumi.Impact.CubicFlux.velocity_square
#print axioms Kasumi.Impact.CubicFlux.jump_order
#print axioms Kasumi.Impact.CubicFlux.velocity_law
