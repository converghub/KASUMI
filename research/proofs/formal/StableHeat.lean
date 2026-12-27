import SlipHeat

/-! In the normalization of the pressure-dependent family, the SUM of
one-sided curl contrasts is linear in shock strength. Calibration avoids
dividing by a small observed contrast. Error estimates are absolute. -/
noncomputable section
namespace Kasumi.StableHeat
open Real

def H (z : ℝ) := 8*z^3/(2-z)
def clip (v : ℝ) := max 0 (min v 1)
def inferZ (a b : ℝ) := clip ((a+b)/(4*√6))

theorem increment {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x ≤ y) :
    0 ≤ H y-H x ∧ H y-H x ≤ 32*(y-x) := by
  have ha : 1 ≤ 2-x := by linarith only [hxy,hy]
  have hb : 1 ≤ 2-y := by linarith only [hy]
  have h1 : 0 < 2-x := by linarith
  have h2 : 0 < 2-y := by linarith
  have h3 : 0 ≤ y := hx.trans hxy
  let Q := (2-x)*y^2 + (2-y)*x^2 + 2*x*y
  have hp : 0 ≤ Q := by unfold Q; positivity
  have hf : Q ≤ 4 := by
    have hu : x ≤ 1 := hxy.trans hy
    have e : y^2 ≤ 1 := by nlinarith
    have f : x^2 ≤ 1 := by nlinarith
    unfold Q
    nlinarith only [mul_le_mul_of_nonneg_left e h1.le,mul_le_mul_of_nonneg_left f h2.le,
      mul_nonneg hx (sub_nonneg.mpr hy),mul_nonneg h3 (sub_nonneg.mpr hu)]
  have hc : 1 ≤ (2-x)*(2-y) := one_le_mul_of_one_le_of_one_le ha hb
  have he : H y-H x = 8*(y-x)*Q / ((2-x)*(2-y)) := by
    unfold H Q
    field_simp
    ring
  have hd := sub_nonneg.mpr hxy
  rw [he]
  refine ⟨by positivity,(div_le_iff₀ (mul_pos h1 h2)).mpr ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hf hd,mul_le_mul_of_nonneg_left hc hd]

theorem lipschitz {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    |H x-H y| ≤ 32*|x-y| := by
  rcases le_total x y with he|he
  · have h := increment hx.1 hy.2 he
    rw [abs_sub_comm (H x),abs_sub_comm x,abs_of_nonneg h.1,abs_of_nonneg (sub_nonneg.mpr he)]
    exact h.2
  have h := increment hy.1 hx.2 he
  rw [abs_of_nonneg h.1,abs_of_nonneg (sub_nonneg.mpr he)]
  exact h.2

theorem safe (x : ℝ) : clip x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩

theorem clipped {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) (x : ℝ) :
    |clip x-z| ≤ |x-z| := by
  rcases le_total x 0 with h|h
  · rw [clip,max_eq_left ((min_le_left _ _).trans h),abs_of_nonpos (by linarith [hz.1] : 0-z ≤ 0),
      abs_of_nonpos (by linarith [hz.1] : x-z ≤ 0)]
    linarith
  rcases le_total x 1 with e|e
  · rw [clip,min_eq_left e,max_eq_right h]
  rw [clip,min_eq_right e,max_eq_right zero_le_one,abs_of_nonneg (sub_nonneg.mpr hz.2),
    abs_of_nonneg (sub_nonneg.mpr (hz.2.trans e))]
  linarith

theorem certificate {z A B a b ε δ : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hs : A+B = 4*√6*z) (ha : |a-A| ≤ ε) (hb : |b-B| ≤ δ) :
    |inferZ a b-z| ≤ (ε+δ)/(4*√6) ∧
    |H (inferZ a b)-H z| ≤ 32*((ε+δ)/(4*√6)) := by
  have he : (a+b)/(4*√6)-z = ((a-A)+(b-B))/(4*√6) := by
    have hv : 0 < (4*√6:ℝ) := by positivity
    field_simp
    linarith only [hs]
  have hu : |inferZ a b-z| ≤ (ε+δ)/(4*√6) := by
    refine (clipped hz _).trans ?_
    rw [he,abs_div,abs_of_pos (by positivity : 0 < (4*√6:ℝ))]
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ha hb)) (by positivity)
  exact ⟨hu,(lipschitz (safe _) hz).trans (mul_le_mul_of_nonneg_left hu (by norm_num))⟩

theorem friction {a b A B ε δ : ℝ} (ha : |a-A| ≤ ε) (hb : |b-B| ≤ δ) :
    |a*b-A*B| ≤ ε*|b|+|A| * δ := by
  rw [show a*b-A*B=(a-A)*b+A*(b-B) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
end Kasumi.StableHeat
#print axioms Kasumi.StableHeat.increment
#print axioms Kasumi.StableHeat.lipschitz
#print axioms Kasumi.StableHeat.safe
#print axioms Kasumi.StableHeat.clipped
#print axioms Kasumi.StableHeat.certificate
#print axioms Kasumi.StableHeat.friction
