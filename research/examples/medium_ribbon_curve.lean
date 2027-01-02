import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! An infinite family of smooth transverse displacements. The strips accumulate
on the material plane z = 0. Controlling all derivatives in the series makes
the assembled curve smooth there as well as in the interior of each strip. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Set Filter
open scoped ContDiff RealInnerProductSpace

abbrev Ocean : Type := ℓ²(ℕ, ℝ)

def oceanMode (n : ℕ) : Ocean := lp.single 2 n (1 : ℝ)

theorem ocean_read (n : ℕ) (v : Ocean) : ⟪oceanMode n,v⟫ = v n := by
  rw [oceanMode, lp.inner_single_left]
  simp

theorem ocean_orthonormal : Orthonormal ℝ oceanMode := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [ocean_read, oceanMode, lp.single_apply, Pi.single_apply]

theorem ocean_infinite : ¬ FiniteDimensional ℝ Ocean := by
  intro h
  have := ocean_orthonormal.linearIndependent.finite
  exact not_finite ℕ

def ribbonCenter (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

theorem ribbon_center_pos (n : ℕ) : 0 < ribbonCenter n := by
  unfold ribbonCenter
  positivity

theorem ribbon_center_succ (n : ℕ) : ribbonCenter (n+1) = ribbonCenter n / 2 := by
  unfold ribbonCenter
  rw [pow_succ]
  ring

theorem ribbon_center_anti : StrictAnti ribbonCenter := by
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [ribbon_center_succ]
  linarith only [ribbon_center_pos n]

theorem ribbon_center_inside (n : ℕ) : |ribbonCenter n| ≤ 1 := by
  rw [abs_of_pos (ribbon_center_pos n)]
  refine (ribbon_center_anti.antitone (Nat.zero_le n)).trans ?_
  norm_num [ribbonCenter]

/-- The explicit transition is g(u)/(g(u)+g(1-u)) with g(u) = exp(-1/u)
for u > 0 and g(u) = 0 elsewhere. -/
def ribbonShape (x : ℝ) : ℝ := Real.smoothTransition (2 - |8 * (x - 1)|)

theorem ribbon_shape_smooth : ContDiff ℝ ∞ ribbonShape := by
  have hf : ContDiff ℝ ∞ (fun x : ℝ => ((2 : ℝ), 8 * (x - 1))) :=
    contDiff_const.prodMk (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have he := (ContDiffBumpBase.ofInnerProductSpace ℝ).smooth.comp_contDiff hf
    (by intro x; exact ⟨show (1:ℝ) < 2 by norm_num, mem_univ _⟩)
  change ContDiff ℝ ∞ (fun x : ℝ =>
    Real.smoothTransition ((2 - ‖8 * (x - 1)‖) / (2 - 1))) at he
  simp only [show (2:ℝ) - 1 = 1 by norm_num, div_one, Real.norm_eq_abs] at he
  exact he

theorem ribbon_shape_inside {x : ℝ} (h : ribbonShape x ≠ 0) : 3/4 < x ∧ x < 5/4 := by
  have ha : 0 < 2 - |8 * (x - 1)| := lt_of_not_ge fun hle =>
    h (Real.smoothTransition.zero_iff_nonpos.mpr hle)
  have hb := abs_lt.mp (sub_pos.mp ha)
  constructor <;> linarith only [hb]

theorem ribbon_shape_compact : HasCompactSupport ribbonShape := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (3/4:ℝ)) (b := 5/4))
  intro t ht
  exact ⟨(ribbon_shape_inside ht).1.le, (ribbon_shape_inside ht).2.le⟩

def ribbonBump (n : ℕ) (t : ℝ) : ℝ := ribbonShape (2^(n+1) * t)

theorem ribbon_bump_smooth (n : ℕ) : ContDiff ℝ ∞ (ribbonBump n) :=
  ribbon_shape_smooth.comp (contDiff_const.mul contDiff_id)

theorem ribbon_center_cancel (n : ℕ) : (2:ℝ)^(n+1) * ribbonCenter n = 1 := by
  rw [ribbonCenter, ← mul_pow]
  norm_num

theorem ribbon_inside {t : ℝ} {n : ℕ} (h : ribbonBump n t ≠ 0) :
    3 * ribbonCenter n / 4 < t ∧ t < 5 * ribbonCenter n / 4 := by
  have ht := ribbon_shape_inside (x := 2^(n+1) * t) h
  have hmul : 0 < (2:ℝ)^(n+1) := by positivity
  constructor <;> apply lt_of_mul_lt_mul_left _ hmul.le <;>
    nlinarith only [ht, ribbon_center_cancel n]

theorem ribbon_separate {t : ℝ} {n m : ℕ} (h : ribbonBump n t ≠ 0)
    (h' : ribbonBump m t ≠ 0) (hlt : n < m) : False := by
  have hgap := ribbon_center_anti.antitone (show n + 1 ≤ m from hlt)
  rw [ribbon_center_succ] at hgap
  linarith only [hgap, ribbon_center_pos n, (ribbon_inside h).1, (ribbon_inside h').2]

theorem ribbon_unique {t : ℝ} {n : ℕ} (h : ribbonBump n t ≠ 0) {m : ℕ} (hne : m ≠ n) :
    ribbonBump m t = 0 := by
  by_contra h'
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ribbon_separate h' h hlt
  · exact ribbon_separate h h' hlt

def ribbonMode (n : ℕ) (t : ℝ) : Ocean := ribbonBump n t • oceanMode (n+2)

theorem ribbon_mode_smooth (n : ℕ) : ContDiff ℝ ∞ (ribbonMode n) :=
  (ribbon_bump_smooth n).smul contDiff_const

theorem ribbon_mode_compact (n : ℕ) : HasCompactSupport (ribbonMode n) := by
  suffices HasCompactSupport (ribbonBump n) from this.smul_right
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := 3 * ribbonCenter n / 4) (b := 5 * ribbonCenter n / 4))
  intro t ht
  exact ⟨(ribbon_inside ht).1.le, (ribbon_inside ht).2.le⟩

def ribbonWeight (n : ℕ) : ℝ := (1/2 : ℝ)^(n*(n+1))

theorem ribbon_weight_pos (n : ℕ) : 0 < ribbonWeight n := by
  unfold ribbonWeight
  positivity

theorem ribbon_shape_bound (j : ℕ) : ∃ B : ℝ, ∀ x, ‖iteratedDeriv j ribbonShape x‖ ≤ B := by
  have hc := ribbon_shape_smooth.continuous_iteratedFDeriv
    (show (j : WithTop ℕ∞) ≤ ∞ by exact_mod_cast le_top)
  have hs := ribbon_shape_compact.iteratedFDeriv (𝕜 := ℝ) j
  obtain ⟨B, hB⟩ := hc.norm.bddAbove_range_of_hasCompactSupport (hs.comp_left norm_zero)
  refine ⟨B, fun x => ?_⟩
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact hB (mem_range_self x)

/-- At fixed order j, differentiating the n-th profile costs 2^((n+1)j).
Its explicit amplitude absorbs that cost whenever n > j. -/
theorem ribbon_scale {n j : ℕ} (hj : j < n) :
    ribbonWeight n * ((2:ℝ)^(n+1))^j ≤ (1/2 : ℝ)^n := by
  rw [ribbonWeight, ← pow_mul]
  have he : n + (n+1)*j ≤ n*(n+1) := by
    nlinarith only [Nat.mul_le_mul_left (n+1) hj]
  calc
    _ ≤ (1/2 : ℝ)^(n + (n+1)*j) * 2^((n+1)*j) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) he)
        (by positivity)
    _ = _ := by rw [pow_add, mul_assoc, ← mul_pow]; norm_num

theorem ribbon_derivative (n j : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ j (ribbonWeight n • ribbonMode n) x‖ =
      (ribbonWeight n * ((2:ℝ)^(n+1))^j) * ‖iteratedDeriv j ribbonShape (2^(n+1)*x)‖ := by
  have hi : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  let g := LinearIsometry.toSpanSingleton ℝ Ocean (ocean_orthonormal.norm_eq_one (n+2))
  have he : ‖iteratedFDeriv ℝ j (ribbonMode n) x‖ =
      ‖iteratedFDeriv ℝ j (ribbonBump n) x‖ :=
    g.norm_iteratedFDeriv_comp_left (ribbon_bump_smooth n).contDiffAt hi
  rw [iteratedFDeriv_const_smul_apply ((ribbon_mode_smooth n).contDiffAt.of_le hi),
    norm_smul _ (iteratedFDeriv ℝ j (ribbonMode n) x),
    Real.norm_of_nonneg (ribbon_weight_pos n).le, he,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    show ribbonBump n = (fun t => ribbonShape (2^(n+1) * t)) from rfl,
    iteratedDeriv_comp_const_mul (ribbon_shape_smooth.of_le hi), norm_mul,
    Real.norm_of_nonneg (by positivity), mul_assoc]

def ribbon (t : ℝ) : Ocean := ∑' n, (ribbonWeight n • ribbonMode n) t

theorem ribbon_smooth : ContDiff ℝ ∞ ribbon := by
  choose B hB using ribbon_shape_bound
  refine contDiff_tsum_of_eventually
    (fun n => (ribbon_mode_smooth n).const_smul (ribbonWeight n))
    (fun j _ => (summable_geometric_of_lt_one
      (show (0:ℝ) ≤ 1 / 2 by norm_num) (by norm_num)).mul_right (B j)) ?_
  intro j _
  rw [Nat.cofinite_eq_atTop]
  refine eventually_atTop.2 ⟨j+1, fun n hn x => ?_⟩
  rw [ribbon_derivative]
  exact mul_le_mul (ribbon_scale hn) (hB j _) (norm_nonneg _) (by positivity)

theorem ribbon_off {t : ℝ} (h : ∀ n, ribbonBump n t = 0) : ribbon t = 0 := by
  simp [ribbon, ribbonMode, h]

theorem ribbon_nonpos {t : ℝ} (ht : t ≤ 0) : ribbon t = 0 := by
  apply ribbon_off
  intro n
  by_contra h
  linarith only [ht, (ribbon_inside h).1, ribbon_center_pos n]

theorem ribbon_on {t : ℝ} {n : ℕ} (h : ribbonBump n t ≠ 0) :
    ribbon t = (ribbonWeight n * ribbonBump n t) • oceanMode (n+2) := by
  unfold ribbon
  rw [tsum_eq_single n]
  · simp only [Pi.smul_apply, ribbonMode, smul_smul]
  · intro m hm
    simp [ribbonMode, ribbon_unique h hm]

theorem ribbon_probe (n : ℕ) :
    ribbon (ribbonCenter n) = ribbonWeight n • oceanMode (n+2) := by
  have h : ribbonBump n (ribbonCenter n) = 1 := by
    rw [ribbonBump, ribbon_center_cancel, ribbonShape]
    exact Real.smoothTransition.one_of_one_le (by norm_num)
  rw [ribbon_on (h.trans_ne one_ne_zero), h, mul_one]

theorem ribbon_orthogonal (t : ℝ) (v : Ocean) (hv : ∀ n : ℕ, v (n+2) = 0) :
    ⟪ribbon t,v⟫ = 0 := by
  by_cases h : ∀ n, ribbonBump n t = 0
  · rw [ribbon_off h, inner_zero_left]
  push_neg at h
  obtain ⟨n, hn⟩ := h
  rw [ribbon_on hn, real_inner_smul_left, ocean_read, hv, mul_zero]

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.ocean_read
#print axioms Kasumi.FreeBoundary.Medium.ocean_orthonormal
#print axioms Kasumi.FreeBoundary.Medium.ocean_infinite
#print axioms Kasumi.FreeBoundary.Medium.ribbon_center_pos
#print axioms Kasumi.FreeBoundary.Medium.ribbon_center_succ
#print axioms Kasumi.FreeBoundary.Medium.ribbon_center_anti
#print axioms Kasumi.FreeBoundary.Medium.ribbon_center_inside
#print axioms Kasumi.FreeBoundary.Medium.ribbon_shape_smooth
#print axioms Kasumi.FreeBoundary.Medium.ribbon_shape_inside
#print axioms Kasumi.FreeBoundary.Medium.ribbon_shape_compact
#print axioms Kasumi.FreeBoundary.Medium.ribbon_bump_smooth
#print axioms Kasumi.FreeBoundary.Medium.ribbon_center_cancel
#print axioms Kasumi.FreeBoundary.Medium.ribbon_inside
#print axioms Kasumi.FreeBoundary.Medium.ribbon_separate
#print axioms Kasumi.FreeBoundary.Medium.ribbon_unique
#print axioms Kasumi.FreeBoundary.Medium.ribbon_mode_smooth
#print axioms Kasumi.FreeBoundary.Medium.ribbon_mode_compact
#print axioms Kasumi.FreeBoundary.Medium.ribbon_weight_pos
#print axioms Kasumi.FreeBoundary.Medium.ribbon_shape_bound
#print axioms Kasumi.FreeBoundary.Medium.ribbon_scale
#print axioms Kasumi.FreeBoundary.Medium.ribbon_derivative
#print axioms Kasumi.FreeBoundary.Medium.ribbon_smooth
#print axioms Kasumi.FreeBoundary.Medium.ribbon_off
#print axioms Kasumi.FreeBoundary.Medium.ribbon_nonpos
#print axioms Kasumi.FreeBoundary.Medium.ribbon_on
#print axioms Kasumi.FreeBoundary.Medium.ribbon_probe
#print axioms Kasumi.FreeBoundary.Medium.ribbon_orthogonal
