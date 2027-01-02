import medium_ann_inverse_fit

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus

/-! Perturbations of six taps. Coefficients of the mechanical map are
held fixed; the force and the relative sliding speed may both be noisy. -/

structure TapNoise (ε : ℝ) (p r : Taps) : Prop where
  inner : |p.inner - r.inner| ≤ ε
  middle : |p.middle - r.middle| ≤ ε
  bond : |p.bond - r.bond| ≤ ε
  outer : |p.outer - r.outer| ≤ ε
  force : |p.force - r.force| ≤ ε
  slip : |p.slip - r.slip| ≤ ε

variable {ε a b x y u v d : ℝ}

theorem tap_diff (hx : |x - u| ≤ ε) (hy : |y - v| ≤ ε) (c : ℝ) :
    |x - y - c - (u - v - c)| ≤ 2*ε := by
  rw [show x - y - c - (u - v - c) = x - u - (y - v) by ring, two_mul]
  exact (abs_sub _ _).trans (add_le_add hx hy)

theorem contrast_error (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hx : |x - u| ≤ 2*ε) (hy : |y - v| ≤ 2*ε) :
    |contrast a b x y d - contrast a b u v d| ≤ 2*ε*(a+b)/d := by
  rw [show contrast a b x y d - contrast a b u v d =
    (a*(x-u)-b*(y-v))/d by unfold contrast; ring, abs_div, abs_of_pos hd]
  refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) hd.le
  rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx ha.le)
    (mul_le_mul_of_nonneg_left hy hb.le)).trans_eq (by ring)

theorem sleeve_error (hx : |x - u| ≤ ε) (hy : |y - v| ≤ ε) (he : ε < y) :
    |x / y - u / v| ≤ ε * (1 + |x / y|) / (y - ε) ∧
    |x * y - u * v| ≤ ε * (|x| + |y| + ε) := by
  have hε := (abs_nonneg _).trans hy
  have hy₀ := hε.trans_lt he
  have hv : y - ε ≤ v := by linarith only [(abs_le.mp hy).2]
  have hv₀ := (sub_pos.mpr he).trans_le hv
  constructor
  · rw [show x/y - u/v = ((x-u)-x/y*(y-v))/v by field_simp; ring,
      abs_div, abs_of_pos hv₀]
    apply le_trans _ (div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr he) hv)
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) hv₀.le
    rw [abs_mul]
    exact (add_le_add hx (mul_le_mul_of_nonneg_left hy (abs_nonneg _))).trans_eq (by ring)
  · have h : |v| ≤ |y|+ε := by
      have hv' := abs_sub_abs_le_abs_sub v y
      rw [abs_sub_comm v y] at hv'
      linarith only [hv',hy]
    rw [show x*y - u*v = x*(y-v) + (x-u)*v by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
      (mul_le_mul hx h (abs_nonneg _) hε)).trans_eq (by ring)

theorem visc_weight_add (H q m u : ℝ) :
    viscWeight H q m + viscWeight H m u = viscWeight H q u := by
  unfold viscWeight
  ring

theorem darcy_weight_add (H q m u : ℝ) :
    darcyWeight H m u + darcyWeight H q m = darcyWeight H q u := by
  unfold darcyWeight
  ring

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.tap_diff
#print axioms Kasumi.FreeBoundary.Medium.Annulus.contrast_error
#print axioms Kasumi.FreeBoundary.Medium.Annulus.sleeve_error
#print axioms Kasumi.FreeBoundary.Medium.Annulus.visc_weight_add
#print axioms Kasumi.FreeBoundary.Medium.Annulus.darcy_weight_add
