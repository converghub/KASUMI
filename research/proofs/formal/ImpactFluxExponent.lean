import ImpactFluxLocal

/-! Variation of the material parameter at fixed normal Mach. A uniform upper constant and a strict separation inside the interval. -/
noncomputable section
namespace Kasumi.Impact.CubicFlux
open Real Set Filter Shape
open scoped Topology

variable {g r t x y : ℝ}

variable {α w u v : ℝ} {n : ℕ}


theorem rate_gap (n : ℕ) (u v : ℝ) :
    rate v n - rate u n = (n+1:ℝ)/(n+4:ℝ)*(v-u) := by
  unfold rate
  ring

theorem coeff_gap (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (h : u ≤ v)
    (n : ℕ) : coeff v n - coeff u n ∈ Icc 0 (6*(v-u)) := by
  have he := sub_nonneg.mpr h
  induction n with
  | zero => rw [coeff,coeff,sub_self]; exact ⟨le_rfl,by positivity⟩
  | succ n ih =>
    have h₁ := rate_mem hv n
    have h₂ := coeff_pos hu n
    have h₃ : 0 ≤ rate v n - rate u n := by rw [rate_gap]; positivity
    have h₄ : rate v n ≤ (n+3:ℝ)/(n+4:ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [mul_le_of_le_one_right (show 0 ≤ (n+1:ℝ) by positivity) hv.2]
    rw [coeff,coeff]
    constructor
    · exact sub_nonneg.mpr (mul_le_mul (sub_nonneg.mp ih.1) (sub_nonneg.mp h₃)
        (rate_mem hu n).1.le (coeff_pos hv n).le)
    rw [show coeff v n*rate v n - coeff u n*rate u n =
        (coeff v n - coeff u n)*rate v n + coeff u n*(rate v n-rate u n) by ring]
    have h₅ : rate v n - rate u n ≤ (n+3:ℝ)/(n+4:ℝ)*(v-u) := by
      rw [rate_gap]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (by positivity)) he
    refine (add_le_add (mul_le_mul ih.2 h₄ h₁.1.le (by positivity))
      (mul_le_mul (coeff_bound hu n) h₅ h₃ (h₂.le.trans (coeff_bound hu n)))).trans_eq ?_
    rw [majorant]
    field_simp
    ring

theorem series_order (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (h : u ≤ v) (hw : w ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    (1-w)*(series v (n+2) w-series u (n+2) w) ∈
      Icc ((1-w)*((v-u)/2*w)) (6*(v-u)*(w-w^(n+2))) := by
  have hz := sub_pos.mpr hw.2
  have hp := hw.1
  induction n with
  | zero =>
    norm_num [series,coeff,rate]
    constructor
    · exact le_of_eq (by ring)
    linarith only [mul_nonneg (sub_nonneg.mpr h) (mul_pos hp hz).le]
  | succ n ih =>
    have he := coeff_gap hu hv h (n+2)
    have ht := mul_pos hz (pow_pos hp (n+2))
    have hs (a : ℝ) : series a (n+1+2) w = series a (n+2) w + coeff a (n+2)*w^(n+2) := rfl
    rw [hs,hs,show n+1+2 = (n+2)+1 from rfl,pow_succ w (n+2)]
    constructor
    · linarith only [ih.1,mul_nonneg ht.le he.1]
    linarith only [ih.2,mul_le_mul_of_nonneg_left he.2 ht.le]

end Kasumi.Impact.CubicFlux
#print axioms Kasumi.Impact.CubicFlux.rate_gap
#print axioms Kasumi.Impact.CubicFlux.coeff_gap
#print axioms Kasumi.Impact.CubicFlux.series_order
