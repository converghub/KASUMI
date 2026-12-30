import ImpactInterface

/-! A two-sided family of entropy shifts. The same strip contains both
shock states for every shift in the window, including both endpoints.
Its entropy coordinate is unbounded below. -/
noncomputable section
namespace Kasumi.Impact.CrystalStability
open Coupled Interface PhaseAffine

def bend (d z τ : ℝ) :=
  let y := (1-τ)/d
  60 * z * (y*(1-y)) * (1-2*y) / d^2

def theta (d z τ s : ℝ) := Real.exp (s + shift d z τ)

def gap (A : Crystal) (d : ℝ) := specificEntropy A d - specificEntropy A 0
def ceiling (A : Crystal) (d : ℝ) := Real.exp (specificEntropy A d + gap A d)

def window (A : Crystal) (d : ℝ) :=
  min (gap A d / 2)
    (min (A.K * d^2 / (30 * ceiling A d)) (A.p * d / (4 * ceiling A d)))

def Strip (A : Crystal) (d τ s : ℝ) : Prop :=
  1-d ≤ τ ∧ τ ≤ 1 ∧ s ≤ specificEntropy A d + gap A d / 2

theorem bend_derivative (d z τ : ℝ) : HasDerivAt (shiftSlope d z) (bend d z τ) τ := by
  have h := ((hasDerivAt_id' τ).const_sub 1).div_const d
  apply ((((h.pow 2).const_mul (-30*z)).mul ((h.const_sub 1).pow 2)).div_const d).congr_deriv
  unfold bend
  ring

theorem bend_flat {d : ℝ} (hd : 0 < d) (z : ℝ) {δ : ℝ} (hδ : δ = 0 ∨ δ = d) :
    bend d z (1-δ) = 0 := (bend_derivative d z _).unique (slope_flat hd z hδ)

theorem profile_bounds {y : ℝ} (hl : 0 ≤ y) (hu : y ≤ 1) :
    |10*y^3 - 15*y^4 + 6*y^5| ≤ 1 ∧ |y*(1-y)| ≤ 1/4 ∧ |1-2*y| ≤ 1 := by
  have hy := sub_nonneg.mpr hu
  have h : 0 ≤ 10*y^3 - 15*y^4 + 6*y^5 := by
    rw [show 10*y^3 - 15*y^4 + 6*y^5 = y^3 * (1+3*(1-y)+6*(1-y)^2) by ring]
    positivity
  have h' : 0 ≤ (1-y)^3 * (1+3*y+6*y^2) := by positivity
  rw [abs_of_nonneg h,abs_of_nonneg (mul_nonneg hl hy)]
  exact ⟨by linarith only [h'],by nlinarith only [sq_nonneg (2*y-1)],
    abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩⟩

theorem shift_bounds {d τ : ℝ} (hd : 0 < d) (hl : 1-d ≤ τ) (hu : τ ≤ 1) (z : ℝ) :
    |shift d z τ| ≤ |z| ∧ |shiftSlope d z τ| ≤ 2 * |z| / d ∧
    |bend d z τ| ≤ 15 * |z| / d^2 := by
  let y := (1-τ)/d
  have h₀ : 0 ≤ y := div_nonneg (sub_nonneg.mpr hu) hd.le
  have h₁ : y ≤ 1 := (div_le_iff₀ hd).mpr (by linarith only [hl])
  obtain ⟨h,h',h''⟩ := profile_bounds h₀ h₁
  refine ⟨?_,?_,?_⟩
  · rw [shift,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg z) h
  · change |(-30) * z * y^2 * (1-y)^2 / d| ≤ _
    rw [abs_div,abs_of_pos hd,mul_assoc _ (y^2),←mul_pow,abs_mul,abs_mul,abs_pow]
    apply div_le_div_of_nonneg_right _ hd.le
    calc
      _ ≤ |(-30:ℝ)| * |z| * (1/4)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h' 2) (by positivity)
      _ ≤ 2 * |z| := by norm_num; linarith only [abs_nonneg z]
  change |60 * z * (y*(1-y)) * (1-2*y) / d^2| ≤ _
  rw [abs_div,abs_of_pos (sq_pos_of_pos hd),abs_mul,abs_mul,abs_mul]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  calc
    _ ≤ |(60:ℝ)| * |z| * (1/4) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left h' (by positivity)) h'' (abs_nonneg _)
        (by positivity)
    _ = 15 * |z| := by norm_num; ring

variable (A : Crystal) {d τ s z : ℝ}

theorem gap_pos (hd : 0 < d) : 0 < gap A d := sub_pos.mpr (crystal_entropy A hd)

theorem ceiling_pos (d : ℝ) : 0 < ceiling A d := Real.exp_pos _

theorem window_pos (hd : 0 < d) : 0 < window A d := by
  have h := gap_pos A hd
  have ht := ceiling_pos A d
  have hk := A.bulk
  have hp := A.compression
  unfold window
  positivity

theorem traces_in_strip (hd : 0 < d) (hz : |z| ≤ window A d) :
    Strip A d 1 (specificEntropy A 0) ∧
    Strip A d (1-d) (specificEntropy A d - z) ∧
    specificEntropy A 0 < specificEntropy A d - z := by
  have hg := gap_pos A hd
  have h := abs_le.mp (hz.trans (min_le_left _ _))
  unfold gap at hg h
  unfold Strip gap
  refine ⟨⟨by linarith,le_rfl,by linarith⟩,⟨le_rfl,by linarith,by linarith⟩,by linarith⟩

theorem theta_bounds (hd : 0 < d) (hz : |z| ≤ window A d) (hs : Strip A d τ s) :
    0 < theta d z τ s ∧ theta d z τ s ≤ ceiling A d := by
  have h := (le_abs_self _).trans (((shift_bounds hd hs.1 hs.2.1 z).1.trans hz).trans
    (min_le_left (gap A d/2) _))
  exact ⟨Real.exp_pos _, Real.exp_le_exp.mpr (by linarith only [hs.2.2,h])⟩

theorem pressure_budget (hz : |z| ≤ window A d) :
    4 * ceiling A d * |z| ≤ A.p*d := by
  have hc := ceiling_pos A d
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity : 0 < 4 * ceiling A d)).mp
    (hz.trans ((min_le_right _ _).trans (min_le_right _ _)))

theorem bulk_budget (hz : |z| ≤ window A d) :
    30 * ceiling A d * |z| ≤ A.K*d^2 := by
  have hc := ceiling_pos A d
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity : 0 < 30 * ceiling A d)).mp
    (hz.trans ((min_le_right _ _).trans (min_le_left _ _)))

theorem margins (hd : 0 < d) (hz : |z| ≤ window A d) (hs : Strip A d τ s) :
    |theta d z τ s * shiftSlope d z τ| ≤ A.p / 2 ∧
    |theta d z τ s * bend d z τ| ≤ A.K / 2 := by
  obtain ⟨ht,hc⟩ := theta_bounds A hd hz hs
  obtain ⟨_,hp,hk⟩ := shift_bounds hd hs.1 hs.2.1 z
  rw [abs_mul,abs_mul,abs_of_pos ht]
  constructor
  · refine (mul_le_mul hc hp (abs_nonneg _) (ceiling_pos A d).le).trans ?_
    rw [←mul_div_assoc,div_le_iff₀ hd]
    linarith only [pressure_budget A hz]
  refine (mul_le_mul hc hk (abs_nonneg _) (ceiling_pos A d).le).trans ?_
  rw [←mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hd)]
  linarith only [bulk_budget A hz]

end Kasumi.Impact.CrystalStability
#print axioms Kasumi.Impact.CrystalStability.bend_derivative
#print axioms Kasumi.Impact.CrystalStability.bend_flat
#print axioms Kasumi.Impact.CrystalStability.profile_bounds
#print axioms Kasumi.Impact.CrystalStability.shift_bounds
#print axioms Kasumi.Impact.CrystalStability.gap_pos
#print axioms Kasumi.Impact.CrystalStability.ceiling_pos
#print axioms Kasumi.Impact.CrystalStability.window_pos
#print axioms Kasumi.Impact.CrystalStability.traces_in_strip
#print axioms Kasumi.Impact.CrystalStability.theta_bounds
#print axioms Kasumi.Impact.CrystalStability.pressure_budget
#print axioms Kasumi.Impact.CrystalStability.bulk_budget
#print axioms Kasumi.Impact.CrystalStability.margins
