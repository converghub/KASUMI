import ImpactArcProfileDirected

/-! A fixed-point evaluation of the same triangular recurrence as the exact
series. Both product factors and their convolution are bounded directionally. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

def gridCoeff (u : Bool) (S : ℤ) (a b : ℝ) (n : ℕ) : ℤ :=
  let x := (S:ℝ) * coeff a b n
  if u then ⌈x⌉ else ⌊x⌋

def gridD (u : Bool) (S : ℤ) (P : ℕ → ℤ) (n : ℕ) : ℤ :=
  ((n:ℤ)+1)*P n + divide u (∑ j : Fin n, gridD u S P j.val * P (n-1-j.val)) S
termination_by n
decreasing_by exact j.isLt

theorem gridD_formula (u : Bool) (S : ℤ) (P : ℕ → ℤ) (n : ℕ) :
    gridD u S P n =
      ((n:ℤ)+1)*P n + divide u (∑ j ∈ Finset.range n, gridD u S P j * P (n-1-j)) S := by
  rw [gridD,←Fin.sum_univ_eq_sum_range]

variable {S : ℤ} (hS : 0 < S) {u : Bool}

theorem rounded {x y : ℝ} (h : Covers u x y) :
    Covers u ((if u then ⌈x⌉ else ⌊x⌋ : ℤ) : ℝ) y := by
  refine chain ?_ h
  cases u
  · exact ⟨by exact_mod_cast Int.floor_nonneg.mpr h.1,h.1,Int.floor_le _⟩
  · exact ⟨by exact_mod_cast Int.ceil_nonneg h.1,h.1,Int.le_ceil _⟩

include hS

theorem coarse {a b t w : ℝ} (ha : Covers u t a) (hb : Covers u w b) (n : ℕ) :
    Covers u (gridCoeff u S t w n) ((S:ℝ)*coeff a b n) := by
  apply rounded
  apply positive_product (reflexive u (by exact_mod_cast hS.le))
  unfold coeff
  refine sum_pair ?_ (positive_product hb (reflexive u (h_pos _).le))
  by_cases hn : n = 0
  · simpa only [hn,if_true] using ha
  · simp only [if_neg hn]
    exact reflexive u le_rfl

theorem grid_slope {c : ℕ → ℝ} {P : ℕ → ℤ}
    (hc : ∀ n, Covers u (P n) ((S:ℝ)*c n)) (n : ℕ) :
    Covers u (gridD u S P n) ((S:ℝ)*dc (logCoeff c) n) := by
  have hs : (0:ℝ) < S := by exact_mod_cast hS
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [gridD_formula,Int.cast_add,Int.cast_mul,Int.cast_add,Int.cast_one,
      recurrence,mul_add]
    have hw : Covers u (((n:ℝ)+1)*(P n:ℝ)) (S * dc c n) := by
      rw [dc,mul_left_comm]
      exact positive_product (reflexive u (by positivity)) (hc n)
    refine sum_pair hw ?_
    have hx :
        Covers u (((∑ j ∈ Finset.range n, gridD u S P j * P (n-1-j)):ℤ):ℝ)
          ((S:ℝ)*((S:ℝ)*cross (logCoeff c) c n)) := by
      rw [Int.cast_sum,cross,Finset.mul_sum,Finset.mul_sum]
      apply sum_bounds
      intro j hj
      rw [Int.cast_mul,show (S:ℝ)*(S*(dc (logCoeff c) j * c (n-1-j))) =
        (S*dc (logCoeff c) j)*(S*c (n-1-j)) by ring]
      exact positive_product (ih j hj) (hc _)
    simpa only [mul_div_cancel_left₀ _ hs.ne'] using quotient hS hx

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.gridD_formula
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.rounded
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.coarse
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.grid_slope
