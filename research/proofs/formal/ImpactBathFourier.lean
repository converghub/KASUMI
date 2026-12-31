import ImpactBathBulk

/-! Thermodynamics on the physical unit strips. Heat capacity depends on
a material label. Its conservative transport equation is verified below.
The conductivity is a positive scalar, common to all spatial directions. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled

def effCv (a : Fluid) (b : Bool) (z : X) := a.g.cv / factor b z

def conductivity (d : Setup) (a : Fluid) (b : Bool) (z : X) :=
  a.ρ * ((fluidRate d + drift d (z 0)^2) * (sign b * y b z) + jointRate d) /
    (baseTemp a * (1 + sign b * y b z))

def wetGas (d : Setup) (a : Fluid) (u : ℝ) (b i : Bool) (z : X) :=
  NormalTrace.localState axis (a.state u (lateral d b i z))

variable (d : Setup) (a : Fluid) (u : ℝ) (b i : Bool) (z : X)

theorem sign_sq : sign b ^ 2 = 1 := by
  cases b <;> norm_num [sign]

theorem distance_bounds (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) :
    sign b * y b z ∈ Set.Icc (0 : ℝ) 1 := by
  cases b <;> simp [sign,y,Set.mem_Icc] <;> constructor <;> linarith only [hz.1,hz.2]

theorem factor_pos (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) : 0 < factor b z := by
  obtain ⟨hl,hu⟩ := distance_bounds b z hz
  have h : (sign b * y b z)^2 ≤ 1 := by nlinarith only [hl,hu]
  rw [mul_pow,sign_sq,one_mul] at h
  unfold factor
  linarith only [hu,h]

theorem effCv_pos (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) : 0 < effCv a b z :=
  div_pos a.g.capacity (factor_pos b z hz)

theorem wet_temp_pos (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) : 0 < (wet d a u b i).θ z :=
  mul_pos (baseTemp_pos a) (factor_pos b z hz)

theorem conductivity_pos (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) :
    0 < conductivity d a b z := by
  have hy := (distance_bounds b z hz).1
  have hg := add_pos (fluid_pos d) (sq_pos_of_pos (drift_pos d (z 0)))
  exact div_pos (mul_pos a.density (add_pos_of_nonneg_of_pos
    (mul_nonneg hg.le hy) (joint_pos d)))
    (mul_pos (baseTemp_pos a) (add_pos_of_pos_of_nonneg one_pos hy))

theorem factor_smooth : ContDiff ℝ 1 (factor b) :=
  (contDiff_const.sub (contDiff_const.mul (y_smooth b))).sub
    (((y_smooth b).pow 2).div_const _)

theorem wet_temp_smooth : ContDiff ℝ 1 (wet d a u b i).θ :=
  contDiff_const.mul (factor_smooth b)

theorem factor_dx (k : Slot) :
    dx k (factor b) z = -(sign b + y b z) * basis k 2 := by
  have h := along ((factor_smooth b).differentiable le_rfl z) k
  have g := (film_coord z k 2).add_const (if b then 0 else (-1 : ℝ))
  rw [h.unique (((g.const_mul (sign b)).const_sub 3).sub ((g.pow 2).div_const 2)),ray_zero]
  unfold y
  ring

theorem wet_temp_dx (k : Slot) :
    dx k (wet d a u b i).θ z = -(baseTemp a * (sign b + y b z)) * basis k 2 := by
  change dx k (fun x => baseTemp a * factor b x) z = _
  rw [Chart.product (differentiableAt_const _)
    ((factor_smooth b).differentiable le_rfl z),factor_dx]
  simp [dx]
  ring

theorem effCv_diff (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) :
    DifferentiableAt ℝ (effCv a b) z :=
  (contDiffAt_const.div (factor_smooth b).contDiffAt
    (factor_pos b z hz).ne').differentiableAt le_rfl

theorem effCv_fixed (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) (k : Slot) (hk : k ≠ 2) :
    dx k (effCv a b) z = 0 := by
  have h := along (effCv_diff a b z hz) k
  have e (t : ℝ) : effCv a b (ray k z t) = effCv a b z := by
    simp [effCv,factor,y,ray,basis,Pi.single_apply,hk,Ne.symm hk]
  simp_rw [e] at h
  exact h.unique (hasDerivAt_const _ _)

theorem wet_cv_advected (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) :
    Pulse.material u (lateral d b i) (effCv a b) z = 0 := by
  simp only [Pulse.material,effCv_fixed a b z hz 0 (by decide),
    effCv_fixed a b z hz 1 (by decide),effCv_fixed a b z hz 3 (by decide),mul_zero,add_zero]

theorem wet_cv_conserved (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) :
    divergence (fun k x => mass (wet d a u b i) k x * effCv a b x) z = 0 := by
  rw [wet_convection d a u b i z _ (effCv_diff a b z hz),wet_cv_advected d a u b i z hz,
    mul_zero]

theorem wet_fourier (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) (j : Axis) :
    (wet d a u b i).q z j = -conductivity d a b z * dx j.succ (wet d a u b i).θ z := by
  rw [wet_temp_dx]
  have hs : sign b + y b z = sign b * (1 + sign b * y b z) := by
    rw [mul_add,mul_one,←mul_assoc,←sq,sign_sq,one_mul]
  have h := mul_pos (baseTemp_pos a)
    (add_pos_of_pos_of_nonneg one_pos (distance_bounds b z hz).1)
  fin_cases j <;> simp +decide [basis,Pi.single_apply,wet]
  rw [hs,conductivity,fluidFlux]
  rw [mul_left_comm (baseTemp a) (sign b),mul_left_comm _ (sign b),div_mul_cancel₀ _ h.ne']
  linear_combination -a.ρ * (fluidRate d + drift d (z 0)^2) * y b z * sign_sq b

def effEOS (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) : StiffPhase.EOS :=
  { a.g with cv := effCv a b z, capacity := effCv_pos a b z hz }

theorem wet_matches (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) :
    (wet d a u b i).p z = StiffPhase.p (effEOS a b z hz) (wetGas d a u b i z) ∧
    (wet d a u b i).e z = StiffPhase.e (effEOS a b z hz) (wetGas d a u b i z) ∧
    (wet d a u b i).θ z = StiffPhase.temp (effEOS a b z hz) (wetGas d a u b i z) := by
  refine ⟨?_,?_,?_⟩
  · exact (add_sub_cancel_right a.p a.g.pInf).symm
  · change (a.P / (a.g.γ - 1) + a.g.pInf) / a.ρ + a.g.q =
      a.P / ((a.g.γ - 1) * a.ρ) + a.g.pInf / a.ρ + a.g.q
    rw [add_div,div_div]
  · change a.P / ((a.g.γ - 1) * a.ρ) / a.g.cv * factor b z =
      a.P / ((a.g.γ - 1) * a.ρ) / (a.g.cv / factor b z)
    rw [div_div_eq_mul_div,div_mul_eq_mul_div]

theorem wet_eos (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) :
    let B := wet d a u b i
    B.p z = (a.g.γ - 1) * B.ρ z * (B.e z - a.g.q) - a.g.γ * a.g.pInf ∧
      B.e z = effCv a b z * B.θ z + a.g.pInf / B.ρ z + a.g.q := by
  obtain ⟨hp,he,ht⟩ := wet_matches d a u b i z hz
  dsimp only
  rw [hp,he,ht]
  exact StiffPhase.closure _ _

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.sign_sq
#print axioms Kasumi.Impact.Film.distance_bounds
#print axioms Kasumi.Impact.Film.factor_pos
#print axioms Kasumi.Impact.Film.effCv_pos
#print axioms Kasumi.Impact.Film.wet_temp_pos
#print axioms Kasumi.Impact.Film.conductivity_pos
#print axioms Kasumi.Impact.Film.factor_smooth
#print axioms Kasumi.Impact.Film.wet_temp_smooth
#print axioms Kasumi.Impact.Film.factor_dx
#print axioms Kasumi.Impact.Film.wet_temp_dx
#print axioms Kasumi.Impact.Film.effCv_diff
#print axioms Kasumi.Impact.Film.effCv_fixed
#print axioms Kasumi.Impact.Film.wet_cv_advected
#print axioms Kasumi.Impact.Film.wet_cv_conserved
#print axioms Kasumi.Impact.Film.wet_fourier
#print axioms Kasumi.Impact.Film.wet_matches
#print axioms Kasumi.Impact.Film.wet_eos
