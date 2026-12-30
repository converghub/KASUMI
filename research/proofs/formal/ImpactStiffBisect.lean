import ImpactStiffRead

/-! Finite-budget inversion of the second sensor. At every step the
distance of the true pressure from the search interval is controlled
solely by measurement noise. Residual comparisons use the measured
value, even if it lies outside the feasible range of second pressures. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set Filter
open scoped Topology

variable (o : Shot) (R : Fluid) (L : Load) (y : ℝ)

def stiffSearch : ℕ → ℝ × ℝ
  | 0 => (o.d,stiffRise o)
  | n+1 =>
    let s := stiffSearch n
    let x := (s.1+s.2)/2
    if 0 ≤ stiffProbe R L x y then (x,s.2) else (s.1,x)

def stiffEstimate (n : ℕ) :=
  let s := stiffSearch o R L y n
  (s.1+s.2)/2

def stiffBudget (n : ℕ) (ε : ℝ) :=
  stiffTransfer o R L * ε + (stiffRise o-o.d)/2^(n+1)

variable {o R L y} {a : Fluid} {ε : ℝ} (ha : Fits o a)

include ha in
theorem stiff_bracket (hz : o.Z < R.load.Z o.d) (L : Load) (y : ℝ) (n : ℕ) :
    let s := stiffSearch o R L y n
    let x := (incident o a).star R.load
    let E := stiffTransfer o R L * |y-read o a R L|
    o.d ≤ s.1 ∧ s.1 ≤ s.2 ∧ s.2 ≤ stiffRise o ∧
    s.2-s.1 = (stiffRise o-o.d)/2^n ∧ s.1-x ≤ E ∧ x-s.2 ≤ E := by
  induction n with
  | zero =>
    have hp := mul_nonneg (stiff_transfer_pos o R L).le (abs_nonneg (y-read o a R L))
    simp only [stiffSearch,pow_zero,div_one]
    exact ⟨le_rfl,(stiff_rise_gt o).le,le_rfl,trivial,
      (sub_nonpos.mpr (stiff_compress ha hz).le).trans hp,
      (sub_nonpos.mpr (stiff_cap ha R.load)).trans hp⟩
  | succ n ih =>
    let s := stiffSearch o R L y n
    let m := (s.1+s.2)/2
    have hlo : o.d ≤ s.1 := ih.1
    have hle : s.1 ≤ s.2 := ih.2.1
    have hhi : s.2 ≤ stiffRise o := ih.2.2.1
    have hm : s.1 ≤ m := by unfold m; linarith only [hle]
    have hm' : m ≤ s.2 := by unfold m; linarith only [hle]
    have hm₁ := hlo.trans hm
    have hm₂ := hm'.trans hhi
    have hw : (stiffRise o-o.d)/2^(n+1) = (s.2-s.1)/2 := by
      rw [pow_succ,div_mul_eq_div_div,←ih.2.2.2.1]
    have he := stiff_probe_margin ha R L ⟨hm₁,hm₂⟩ y
    rw [show stiffSearch o R L y (n+1) =
      if 0 ≤ stiffProbe R L m y then (m,s.2) else (s.1,m) from rfl,hw]
    split_ifs with h
    · refine ⟨hm₁,hm',hhi,?_,he.1 h,ih.2.2.2.2.2⟩
      change s.2-m = _
      unfold m
      ring
    refine ⟨hlo,hm,hm₂,?_,ih.2.2.2.2.1,he.2 h⟩
    change m-s.1 = _
    unfold m
    ring

include ha in
theorem stiff_estimate_error (hz : o.Z < R.load.Z o.d) (hy : |y-read o a R L| ≤ ε) (n : ℕ) :
    |stiffEstimate o R L y n-(incident o a).star R.load| ≤ stiffBudget o R L n ε := by
  obtain ⟨_,_,_,hw,h₁,h₂⟩ := stiff_bracket ha hz L y n
  have he := mul_le_mul_of_nonneg_left hy (stiff_transfer_pos o R L).le
  rw [stiffEstimate,stiffBudget,pow_succ,div_mul_eq_div_div,←hw,abs_le]
  constructor <;> linarith only [h₁,h₂,he]

include ha in
theorem stiff_bisect_gamma (hz : o.Z < R.load.Z o.d) (hy : |y-read o a R L| ≤ ε) (n : ℕ) :
    |stiffGamma o R.load (stiffEstimate o R L y n)-a.g.γ| ≤
      stiffFactor o R.load * stiffBudget o R L n ε :=
  (stiff_gamma_noise ha hz _).trans (mul_le_mul_of_nonneg_left
    (stiff_estimate_error ha hz hy n) (stiff_factor_pos hz).le)

include ha in
theorem stiff_bisect_heat (hz : o.Z < R.load.Z o.d) (hy : |y-read o a R L| ≤ ε) (n : ℕ) :
    |stiffHeat o R.load (stiffEstimate o R L y n)-a.heat o.d| ≤
      o.breadth (stiffFactor o R.load * stiffBudget o R L n ε) :=
  stiff_heat_breadth ha hz (stiff_estimate_error ha hz hy n)

include ha in
theorem stiff_bisect_linear (hz : o.Z < R.load.Z o.d) (hy : |y-read o a R L| ≤ ε) (n : ℕ) :
    |stiffHeat o R.load (stiffEstimate o R L y n)-a.heat o.d| ≤
      stiffThermal o * stiffFactor o R.load * stiffBudget o R L n ε :=
  (stiff_heat_noise ha hz _).trans (mul_le_mul_of_nonneg_left
    (stiff_estimate_error ha hz hy n)
    (mul_pos (stiff_thermal_pos o) (stiff_factor_pos hz)).le)

theorem stiff_vanishing {f e : ℕ → ℝ} {u C : ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ n, |f n-u| ≤ C * stiffBudget o R L n (e n)) :
    Tendsto f atTop (𝓝 u) := by
  have hu := (tendsto_pow_atTop_atTop_of_one_lt
    (show (1:ℝ) < 2 by norm_num)).const_div_atTop (stiffRise o-o.d)
  have hv := ((he.const_mul (stiffTransfer o R L)).add (hu.div_const 2)).const_mul C
  simp only [mul_zero,zero_div,add_zero] at hv
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
    (fun _ => dist_nonneg) (fun n => ?_)
  rw [Real.dist_eq]
  simpa only [stiffBudget,pow_succ,div_mul_eq_div_div] using h n

include ha in
/-- Consistency also holds for a sequence of progressively more accurate
measurements. An exact reading is the constant-sequence case. -/
theorem stiff_bisect_limit (hz : o.Z < R.load.Z o.d) {m : ℕ → ℝ}
    (hm : Tendsto m atTop (𝓝 (read o a R L))) :
    Tendsto (fun n => stiffGamma o R.load (stiffEstimate o R L (m n) n))
      atTop (𝓝 a.g.γ) ∧
    Tendsto (fun n => stiffHeat o R.load (stiffEstimate o R L (m n) n))
      atTop (𝓝 (a.heat o.d)) := by
  have he := tendsto_iff_dist_tendsto_zero.mp hm
  simp only [Real.dist_eq] at he
  exact ⟨stiff_vanishing he (fun n => stiff_bisect_gamma ha hz (le_refl _) n),
    stiff_vanishing he (fun n => stiff_bisect_linear ha hz (le_refl _) n)⟩

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.stiff_bracket
#print axioms Kasumi.Impact.Echo.stiff_estimate_error
#print axioms Kasumi.Impact.Echo.stiff_bisect_gamma
#print axioms Kasumi.Impact.Echo.stiff_bisect_heat
#print axioms Kasumi.Impact.Echo.stiff_bisect_linear
#print axioms Kasumi.Impact.Echo.stiff_vanishing
#print axioms Kasumi.Impact.Echo.stiff_bisect_limit
