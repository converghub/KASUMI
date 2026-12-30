import ImpactFluxJump

/-! Construct every possible correction at one and the same velocity decrease. The density and full EOS remain unchanged, the effective upstream pressure varies. -/
noncomputable section
namespace Kasumi.Impact.CubicFlux
open Real Set Filter Shape
open scoped Topology

variable {g r t x y : ℝ}

variable (a : Fluid) {d : ℝ}


variable {u : ℝ}

def jumpFor (ρ u r : ℝ) := r/(r-1)*ρ*u^2

theorem prescribed_pos (hu : 0 < u) (hr : 1 < r) : 0 < jumpFor a.ρ u r :=
  mul_pos (mul_pos (div_pos (zero_lt_one.trans hr) (sub_pos.mpr hr)) a.density)
    (sq_pos_of_pos hu)

def effective (g d r : ℝ) := d*((g+1)-(g-1)*r)/(2*g*(r-1))

theorem effective_pos (hg : 1 < g) (hd : 0 < d) (hr : r ∈ Ioo 1 (saturation g)) :
    0 < effective g d r := by
  have he := (lt_div_iff₀ (sub_pos.mpr hg)).mp hr.2
  exact div_pos (mul_pos hd (sub_pos.mpr (by rwa [mul_comm])))
    (mul_pos (by positivity) (sub_pos.mpr hr.1))

def initial_state (hu : 0 < u) (hr : r ∈ Ioo 1 (saturation a.g.γ)) : Fluid :=
  let d := jumpFor a.ρ u r
  let P := effective a.g.γ d r
  { a with p := P-a.g.pInf
           pressure := by
             rw [sub_add_cancel]
             exact effective_pos a.g.exponent (prescribed_pos a hu hr.1) hr }

theorem prescribed_r (hu : 0 < u) (hr : r ∈ Ioo 1 (saturation a.g.γ)) :
    (initial_state a hu hr).r (jumpFor a.ρ u r) = r := by
  have hd := prescribed_pos a hu hr.1
  apply (rise_iff (initial_state a hu hr) hd.le hr).mpr
  have hg := zero_lt_one.trans a.g.exponent
  have he := sub_pos.mpr hr.1
  have ht : 0 < (a.g.γ+1)-(a.g.γ-1)*r := sub_pos.mpr
    (by rw [mul_comm]; exact (lt_div_iff₀ (sub_pos.mpr a.g.exponent)).mp hr.2)
  simp only [rise,initial_state,Fluid.A,Fluid.P,sub_add_cancel,effective]
  field_simp
  ring

theorem jump_recover (hd : 0 < d) : jumpFor a.ρ (a.v d) (a.r d) = d := by
  have hk := a.K_pos hd.le
  have hr := a.r_pos hd.le
  have hp := a.density
  have he : a.r d-1 = d*a.r d/a.K d := by
    rw [eq_div_iff hk.ne']
    linarith only [Caloric.compression a hd.le]
  rw [jumpFor,he,velocity_square a hd.le]
  field_simp
  ring

theorem prescribed_u (hu : 0 < u) (hr : r ∈ Ioo 1 (saturation a.g.γ)) :
    (initial_state a hu hr).v (jumpFor a.ρ u r) = u := by
  have hd := prescribed_pos a hu hr.1
  have hh := jump_recover (initial_state a hu hr) hd
  rw [prescribed_r] at hh
  have hp : 0 < r/(r-1)*a.ρ := mul_pos
    (div_pos (zero_lt_one.trans hr.1) (sub_pos.mpr hr.1)) a.density
  exact (sq_eq_sq₀ ((initial_state a hu hr).v_pos hd).le hu.le).mp (mul_left_cancel₀ hp.ne' hh)

end Kasumi.Impact.CubicFlux
#print axioms Kasumi.Impact.CubicFlux.prescribed_pos
#print axioms Kasumi.Impact.CubicFlux.effective_pos
#print axioms Kasumi.Impact.CubicFlux.prescribed_r
#print axioms Kasumi.Impact.CubicFlux.jump_recover
#print axioms Kasumi.Impact.CubicFlux.prescribed_u
