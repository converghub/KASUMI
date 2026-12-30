import ImpactLayer

/-! Finite compression into a stiffened gas, parameterised by the rise d in
physical pressure. The two secant moduli K and K - d also control the
normal speeds measured in the frame of a moving interface. -/
noncomputable section
namespace Kasumi.Impact

structure Fluid where
  g : StiffPhase.EOS
  ρ : ℝ
  p : ℝ
  density : 0 < ρ
  pressure : 0 < p + g.pInf

variable (a : Fluid)

namespace Fluid

def P := a.p + a.g.pInf
def A := a.g.γ * a.P
def B := (a.g.γ + 1) / 2
def K (d : ℝ) := a.A + a.B * d
def Z (d : ℝ) := Real.sqrt (a.ρ * a.K d)
def r (d : ℝ) := a.K d / (a.K d - d)
def v (d : ℝ) := d / a.Z d
def s (d : ℝ) := a.Z d / a.ρ
def c := Real.sqrt (a.A / a.ρ)
def jumpFor (N : ℝ) := a.A * (N^2 - 1) / a.B

theorem P_pos : 0 < a.P := a.pressure

theorem A_pos : 0 < a.A :=
  mul_pos (zero_lt_one.trans a.g.exponent) a.P_pos

theorem B_gt : 1 < a.B := by
  unfold B
  linarith [a.g.exponent]

theorem B_pos : 0 < a.B := zero_lt_one.trans a.B_gt

theorem c_pos : 0 < a.c := Real.sqrt_pos.mpr (div_pos a.A_pos a.density)

theorem c_sq : a.c^2 = a.A / a.ρ :=
  Real.sq_sqrt (div_pos a.A_pos a.density).le

end Fluid

variable {d : ℝ}

namespace Fluid

theorem K_gt (hd : 0 ≤ d) : d < a.K d := by
  unfold K
  nlinarith [a.A_pos,a.B_gt]

theorem K_pos (hd : 0 ≤ d) : 0 < a.K d := hd.trans_lt (a.K_gt hd)

theorem Z_pos (hd : 0 ≤ d) : 0 < a.Z d :=
  Real.sqrt_pos.mpr (mul_pos a.density (a.K_pos hd))

theorem Z_sq (hd : 0 ≤ d) : (a.Z d)^2 = a.ρ * a.K d :=
  Real.sq_sqrt (mul_pos a.density (a.K_pos hd)).le

theorem v_pos (hd : 0 < d) : 0 < a.v d :=
  div_pos hd (a.Z_pos hd.le)

theorem s_pos (hd : 0 ≤ d) : 0 < a.s d :=
  div_pos (a.Z_pos hd) a.density

theorem r_pos (hd : 0 ≤ d) : 0 < a.r d :=
  div_pos (a.K_pos hd) (sub_pos.mpr (a.K_gt hd))

theorem r_gt (hd : 0 < d) : 1 < a.r d :=
  (one_lt_div (sub_pos.mpr (a.K_gt hd.le))).mpr (sub_lt_self _ hd)

theorem Zv (hd : 0 ≤ d) : a.Z d * a.v d = d :=
  mul_div_cancel₀ _ (a.Z_pos hd).ne'

theorem Zs (hd : 0 ≤ d) : a.Z d * a.s d = a.K d := by
  rw [s, ←mul_div_assoc, ←pow_two, a.Z_sq hd, mul_div_cancel_left₀ _ a.density.ne']

theorem faster (hd : 0 ≤ d) : a.v d < a.s d := by
  apply lt_of_mul_lt_mul_left _ (a.Z_pos hd).le
  rw [a.Zv hd, a.Zs hd]
  exact a.K_gt hd

theorem mass (hd : 0 ≤ d) : a.r d * (a.s d - a.v d) = a.s d := by
  apply mul_left_cancel₀ (a.Z_pos hd).ne'
  rw [mul_left_comm,mul_sub,a.Zv hd,a.Zs hd,r,div_mul_cancel₀ _ (sub_pos.mpr (a.K_gt hd)).ne']

theorem rho_s (d : ℝ) : a.ρ * a.s d = a.Z d := mul_div_cancel₀ _ a.density.ne'

theorem rho_post (hd : 0 ≤ d) : 0 < a.ρ * a.r d := mul_pos a.density (a.r_pos hd)

def post (d : ℝ) (hd : 0 ≤ d) : Fluid where
  g := a.g
  ρ := a.ρ * a.r d
  p := a.p + d
  density := a.rho_post hd
  pressure := by linarith [a.pressure]

theorem post_P (hd : 0 ≤ d) : (a.post d hd).P = a.P + d := by
  unfold P post
  dsimp
  ring

theorem relative (hd : 0 ≤ d) : (a.s d / a.c)^2 = 1 + a.B * d / a.A := by
  rw [div_pow,s,div_pow,a.Z_sq hd,a.c_sq,K]
  have h := a.density
  have k := a.A_pos
  field_simp
  ring

theorem shock (hd : 0 < d) : a.c < a.s d := by
  have k := div_pos (mul_pos a.B_pos hd) a.A_pos
  have h := a.relative hd.le
  have hh : 1 < a.s d / a.c := by
    nlinarith [div_pos (a.s_pos hd.le) a.c_pos]
  exact (one_lt_div a.c_pos).mp hh

theorem subsonic (hd : 0 < d) : a.s d - a.v d < (a.post d hd.le).c := by
  have g := a.g.exponent
  have m : (a.s d - a.v d)^2 * (a.ρ * a.r d) = a.K d - d := by
    calc
      _ = a.ρ * a.s d * (a.s d - a.v d) := by
        linear_combination a.ρ * (a.s d - a.v d) * a.mass hd.le
      _ = _ := by rw [a.rho_s,mul_sub,a.Zs hd.le,a.Zv hd.le]
  have t := (a.post d hd.le).c_pos
  have h₂ : (a.s d - a.v d)^2 < (a.post d hd.le).c^2 := by
    rw [c_sq,lt_div_iff₀ (a.post d hd.le).density]
    change (a.s d - a.v d)^2 * (a.ρ * a.r d) < a.g.γ * (a.post d hd.le).P
    rw [m,post_P,K,A,B]
    nlinarith
  nlinarith

theorem realize {N : ℝ} (h : 1 < N) :
    0 < a.jumpFor N ∧ a.s (a.jumpFor N) / a.c = N := by
  have hd : 0 < a.jumpFor N :=
    div_pos (mul_pos a.A_pos (by nlinarith)) a.B_pos
  refine ⟨hd, ?_⟩
  have hv : (a.s (a.jumpFor N) / a.c)^2 = N^2 := by
    rw [a.relative hd.le,jumpFor,mul_div_cancel₀ _ a.B_pos.ne',
      mul_div_cancel_left₀ _ a.A_pos.ne']
    ring
  nlinarith [div_pos (a.s_pos hd.le) a.c_pos]

theorem unique_strength {N : ℝ} (hd : 0 ≤ d) (h : a.s d / a.c = N) :
    d = a.jumpFor N := by
  rw [jumpFor, ←h, a.relative hd,add_sub_cancel_left,mul_div_cancel₀ _ a.A_pos.ne',
    mul_div_cancel_left₀ _ a.B_pos.ne']

end Fluid

end Kasumi.Impact
#print axioms Kasumi.Impact.Fluid.P_pos
#print axioms Kasumi.Impact.Fluid.A_pos
#print axioms Kasumi.Impact.Fluid.B_gt
#print axioms Kasumi.Impact.Fluid.B_pos
#print axioms Kasumi.Impact.Fluid.c_pos
#print axioms Kasumi.Impact.Fluid.c_sq
#print axioms Kasumi.Impact.Fluid.K_gt
#print axioms Kasumi.Impact.Fluid.K_pos
#print axioms Kasumi.Impact.Fluid.Z_pos
#print axioms Kasumi.Impact.Fluid.Z_sq
#print axioms Kasumi.Impact.Fluid.v_pos
#print axioms Kasumi.Impact.Fluid.s_pos
#print axioms Kasumi.Impact.Fluid.r_pos
#print axioms Kasumi.Impact.Fluid.r_gt
#print axioms Kasumi.Impact.Fluid.Zv
#print axioms Kasumi.Impact.Fluid.Zs
#print axioms Kasumi.Impact.Fluid.faster
#print axioms Kasumi.Impact.Fluid.mass
#print axioms Kasumi.Impact.Fluid.rho_s
#print axioms Kasumi.Impact.Fluid.rho_post
#print axioms Kasumi.Impact.Fluid.post_P
#print axioms Kasumi.Impact.Fluid.relative
#print axioms Kasumi.Impact.Fluid.shock
#print axioms Kasumi.Impact.Fluid.subsonic
#print axioms Kasumi.Impact.Fluid.realize
#print axioms Kasumi.Impact.Fluid.unique_strength
