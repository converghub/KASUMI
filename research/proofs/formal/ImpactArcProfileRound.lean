import ImpactArcProfileGridMean

/-! Roundoff in integer units, including perturbation of the two coefficients.
These absolute error lemmas do not assume that the rounded number is positive. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

variable (u : Bool) {S : ℤ} (hS : 0 < S)

theorem floor_gap (m : ℤ) {d : ℤ} (hd : 0 < d) :
    |((m/d:ℤ):ℝ)-m/(d:ℝ)| ≤ 1 := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hl : ((m/d:ℤ):ℝ) ≤ m/(d:ℝ) :=
    (le_div_iff₀ hd').mpr (by exact_mod_cast Int.ediv_mul_le m hd.ne')
  have hu : m/(d:ℝ) < ((m/d:ℤ):ℝ)+1 :=
    (div_lt_iff₀ hd').mpr (by exact_mod_cast Int.lt_ediv_add_one_mul_self m hd)
  rw [abs_le]
  constructor <;> linarith

theorem divide_gap (m : ℤ) {d : ℤ} (hd : 0 < d) :
    |(divide u m d:ℝ)-m/(d:ℝ)| ≤ 1 := by
  cases u
  · exact floor_gap m hd
  · have hh := floor_gap (-m) hd
    rw [Int.cast_neg,neg_div,sub_neg_eq_add] at hh
    change |((-((-m)/d):ℤ):ℝ)-m/(d:ℝ)| ≤ 1
    rw [Int.cast_neg,←neg_add',abs_neg]
    exact hh

theorem rounded_gap (x : ℝ) : |((if u then ⌈x⌉ else ⌊x⌋ : ℤ):ℝ)-x| ≤ 1 := by
  cases u
  · change |(⌊x⌋:ℝ)-x| ≤ 1
    rw [abs_le]
    constructor <;> linarith [Int.floor_le x,Int.lt_floor_add_one x]
  · change |(⌈x⌉:ℝ)-x| ≤ 1
    rw [abs_le]
    constructor <;> linarith [Int.le_ceil x,Int.ceil_lt_add_one x]

theorem coeff_lipschitz (t w a b : ℝ) (n : ℕ) :
    |coeff t w n - coeff a b n| ≤ |t-a| + |w-b| := by
  rw [coeff,coeff,add_sub_add_comm,←sub_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · split
    · exact le_rfl
    · simp
  · rw [abs_mul,abs_of_pos (h_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (h_bounds _).2

include hS in
theorem coeff_gap (t w a b : ℝ) (n : ℕ) :
    |(gridCoeff u S t w n:ℝ)-S*coeff a b n| ≤ 1 + (S:ℝ)*(|t-a| + |w-b|) := by
  have hs : (0:ℝ) < S := by exact_mod_cast hS
  refine (abs_sub_le _ ((S:ℝ) * coeff t w n) _).trans (add_le_add (rounded_gap u _) ?_)
  rw [←mul_sub,abs_mul,abs_of_pos hs]
  exact mul_le_mul_of_nonneg_left (coeff_lipschitz _ _ _ _ _) hs.le

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.floor_gap
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.divide_gap
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.rounded_gap
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.coeff_lipschitz
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.coeff_gap
