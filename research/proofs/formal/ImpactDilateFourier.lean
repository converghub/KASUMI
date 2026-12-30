import ImpactDilateBalance

/-! The heat capacity is a transported material label. Only the transverse
temperature gradient drives the heat flux, with conductivity vanishing
at the strip contact. -/
noncomputable section
namespace Kasumi.Impact.Film.Release
open Coupled

variable (d : Setup) (a : Fluid) (u x t : ℝ) (b i : Bool) {z : X}

def gas (z : X) (hc : 0 < Fan.C a u (Fan.xi x t z)) :=
  NormalTrace.localState axis
    ⟨Fan.rho a u (Fan.xi x t z),Fan.P a u (Fan.xi x t z),(branch d a u x t b i).v z,
      Fan.rho_pos a u hc,Fan.P_pos a u hc⟩

def transverseK (z : X) :=
  Fan.rho a u (Fan.xi x t z) * drift d (z 0)^2 * (sign b * y b z) /
    ((Fan.body a u 0 x t).θ z * (1 + sign b * y b z))

theorem cv_conserved (ht : t < z 0) (hc : 0 < Fan.C a u (Fan.xi x t z))
    (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) :
    divergence (fun k r => mass (branch d a u x t b i) k r * effCv a b r) z = 0 := by
  rw [advected d a u x t b i ht hc (effCv_diff a b z hz),Fin.sum_univ_four,transverse_mass]
  simp only [effCv_fixed a b z hz 0 (by decide),effCv_fixed a b z hz 1 (by decide),
    effCv_fixed a b z hz 3 (by decide),mul_zero,zero_mul,add_zero]

theorem gas_matches (hc : 0 < Fan.C a u (Fan.xi x t z)) (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) :
    let B := branch d a u x t b i
    let G := gas d a u x t b i z hc
    let E := effEOS a b z hz
    B.p z = StiffPhase.p E G ∧ B.e z = StiffPhase.e E G ∧ B.θ z = StiffPhase.temp E G ∧
      wetEntropy a b z = StiffPhase.s E G := by
  refine ⟨rfl,?_,?_,?_⟩
  · change (Fan.P a u (Fan.xi x t z) / (a.g.γ - 1) + a.g.pInf) /
        Fan.rho a u (Fan.xi x t z) + a.g.q =
      Fan.P a u (Fan.xi x t z) / ((a.g.γ - 1) * Fan.rho a u (Fan.xi x t z)) +
        a.g.pInf / Fan.rho a u (Fan.xi x t z) + a.g.q
    rw [add_div,div_div]
  · let H := Fan.P a u (Fan.xi x t z) / ((a.g.γ - 1) * Fan.rho a u (Fan.xi x t z))
    change H / a.g.cv * factor b z = H / (a.g.cv / factor b z)
    rw [div_div_eq_mul_div,div_mul_eq_mul_div]
  · exact congrArg (effCv a b z * ·) (Fan.isentropic a u hc).symm

theorem eos (hc : 0 < Fan.C a u (Fan.xi x t z)) (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) :
    let B := branch d a u x t b i
    B.p z = (a.g.γ - 1) * B.ρ z * (B.e z - a.g.q) - a.g.γ * a.g.pInf ∧
      B.e z = effCv a b z * B.θ z + a.g.pInf / B.ρ z + a.g.q := by
  obtain ⟨hp,he,hθ,_⟩ := gas_matches d a u x t b i hc hz
  dsimp only
  rw [hp,he,hθ]
  exact StiffPhase.closure _ _

theorem temp_pos (hc : 0 < Fan.C a u (Fan.xi x t z)) (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) :
    0 < (branch d a u x t b i).θ z :=
  mul_pos (Fan.temperature a u 0 x t hc) (factor_pos b z hz)

theorem base_smooth (ht : t < z 0) (hc : 0 < Fan.C a u (Fan.xi x t z)) :
    ContDiffAt ℝ 1 (Fan.body a u 0 x t).θ z := by
  obtain ⟨_,hr,hP,_,_⟩ := Fan.profile_smooth a u hc
  have hξ := Fan.xi_smooth x t ht
  exact ((hP.comp z hξ).div (contDiffAt_const.mul (hr.comp z hξ))
    (mul_pos (sub_pos.mpr a.g.exponent) (Fan.rho_pos a u hc)).ne').div_const _

theorem temp_smooth (ht : t < z 0) (hc : 0 < Fan.C a u (Fan.xi x t z)) :
    ContDiffAt ℝ 1 (branch d a u x t b i).θ z :=
  (base_smooth a u x t ht hc).mul (factor_smooth b).contDiffAt

theorem temp_dx (ht : t < z 0) (hc : 0 < Fan.C a u (Fan.xi x t z)) :
    dx 2 (branch d a u x t b i).θ z = -((Fan.body a u 0 x t).θ z * (sign b + y b z)) := by
  let T := (Fan.body a u 0 x t).θ
  have h := (base_smooth a u x t ht hc).differentiableAt le_rfl
  have he : dx 2 T z = 0 := by
    apply (along h 2).unique
    simpa +decide [Fan.body,Fan.xi,ray,basis,Pi.single_apply] using
      (hasDerivAt_const (0 : ℝ) ((Fan.body a u 0 x t).θ z))
  change dx 2 (fun r => T r * factor b r) z = _
  rw [Chart.product h ((factor_smooth b).differentiable le_rfl z),factor_dx,he]
  simp [basis,T]
  ring

theorem transverse_nonneg (hc : 0 < Fan.C a u (Fan.xi x t z))
    (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ transverseK d a u x t b z := by
  have hy := (distance_bounds b z hz).1
  exact div_nonneg (mul_nonneg (mul_nonneg (Fan.rho_pos a u hc).le (sq_nonneg _)) hy)
    (mul_pos (Fan.temperature a u 0 x t hc) (add_pos_of_pos_of_nonneg one_pos hy)).le

theorem transverse_pos (hc : 0 < Fan.C a u (Fan.xi x t z))
    (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) (hne : y b z ≠ 0) :
    0 < transverseK d a u x t b z := by
  have hs : sign b ≠ 0 := by cases b <;> norm_num [sign]
  have hy := lt_of_le_of_ne (distance_bounds b z hz).1 (mul_ne_zero hs hne).symm
  exact div_pos (mul_pos (mul_pos (Fan.rho_pos a u hc) (sq_pos_of_pos (drift_pos d (z 0)))) hy)
    (mul_pos (Fan.temperature a u 0 x t hc) (add_pos one_pos hy))

theorem transverse_zero (z : X) : transverseK d a u x t b (lip b z) = 0 := by
  simp [transverseK,lip_eq]

theorem fourier (ht : t < z 0) (hc : 0 < Fan.C a u (Fan.xi x t z))
    (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) (j : Axis) :
    (branch d a u x t b i).q z j =
      -transverseK d a u x t b z * dx 2 (branch d a u x t b i).θ z * jointNormal j := by
  rw [temp_dx d a u x t b i ht hc]
  have hs : sign b + y b z = sign b * (1 + sign b * y b z) := by
    rw [mul_add,mul_one,←mul_assoc,←sq,sign_sq,one_mul]
  have h := mul_pos (Fan.temperature a u 0 x t hc)
    (add_pos_of_pos_of_nonneg one_pos (distance_bounds b z hz).1)
  fin_cases j <;> simp +decide [jointNormal,branch]
  rw [hs,mul_left_comm ((Fan.body a u 0 x t).θ z) (sign b),mul_left_comm _ (sign b),
    transverseK,div_mul_cancel₀ _ h.ne']
  linear_combination -Fan.rho a u (Fan.xi x t z) * drift d (z 0)^2 * y b z * sign_sq b

end Kasumi.Impact.Film.Release
#print axioms Kasumi.Impact.Film.Release.cv_conserved
#print axioms Kasumi.Impact.Film.Release.gas_matches
#print axioms Kasumi.Impact.Film.Release.eos
#print axioms Kasumi.Impact.Film.Release.temp_pos
#print axioms Kasumi.Impact.Film.Release.base_smooth
#print axioms Kasumi.Impact.Film.Release.temp_smooth
#print axioms Kasumi.Impact.Film.Release.temp_dx
#print axioms Kasumi.Impact.Film.Release.transverse_nonneg
#print axioms Kasumi.Impact.Film.Release.transverse_pos
#print axioms Kasumi.Impact.Film.Release.transverse_zero
#print axioms Kasumi.Impact.Film.Release.fourier
