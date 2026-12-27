import OpticPeak
import OpticGain

/-! The pressure switching sequence consists of strictly increasing rationals in (0,1), and is computable using only neighboring coefficients. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Optic
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z d e B t : ℝ} {f g : ℕ → ℝ}
variable {r : ℤ}

theorem adjacent_break (hn : 2≤N) (hk : N≤k) : breakAt N k<breakAt N (k+1) := by
  have he := (by omega : 0<N)
  have h₁ := positive_coefficient he (by omega : N≤k+1)
  have h₂ := positive_coefficient he (by omega : N≤k+1+1)
  have hh : (coefficient N k:ℚ)*coefficient N (k+2)<(coefficient N (k+1):ℚ)^2 := by
    exact_mod_cast strict_log hn (by omega : N≤k+1)
  rw [breakAt,breakAt,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [hh]

theorem increasing (hn : 2≤N) (hi : N≤ i) (hj : i<j) : breakAt N i<breakAt N j := by
  induction j, hj using Nat.le_induction with
  | base => exact adjacent_break hn hi
  | succ j he ih => exact ih.trans (adjacent_break hn (by omega))

theorem ceiling (hn : 2≤N) (hk : N≤k) : breakAt N k<1 := by
  have h₁ := positive_coefficient (by omega : 0<N) (by omega : N≤k+1+1)
  apply (adjacent_break hn hk).trans_le
  rw [breakAt,div_le_one (by positivity)]
  exact_mod_cast nondecreasing (by omega : 0<N) (k+1)

theorem later (hn : 2≤N) (hi : N≤ i) (hj : i≤j) : breakAt N i≤breakAt N j := by
  rcases hj.eq_or_lt with hh|hh
  · rw [hh]
  exact (increasing hn hi hh).le

theorem climbed (hn : 0<N) (hi : N≤ i) (hj : i≤j) (hx : 0<x)
    (h : ∀ k, N≤k → k<j → (breakAt N k:ℝ)<x) :
    visibility N i x≤visibility N j x := by
  induction j,hj using Nat.le_induction with
  | base => exact le_rfl
  | succ j h₁ ih =>
    exact ((ih fun k hk h' => h k hk (by omega)).trans
      ((growing hn (hi.trans h₁) hx).mpr (h j (by omega) (by omega)).le))

theorem levelled (hn : 2≤N) (hi : N≤ i) (hj : i≤j) (hx : 0<x)
    (h : x≤(breakAt N i:ℝ)) : visibility N j x≤visibility N i x := by
  induction j,hj using Nat.le_induction with
  | base => exact le_rfl
  | succ j h₁ ih =>
    exact ((declining (by omega : 0<N) (hi.trans h₁) hx).mpr
      (h.trans (by exact_mod_cast later hn hi h₁))).trans ih

end Kasumi.Buried.Moment.Higher.Optic
#print axioms Kasumi.Buried.Moment.Higher.Optic.adjacent_break
#print axioms Kasumi.Buried.Moment.Higher.Optic.increasing
#print axioms Kasumi.Buried.Moment.Higher.Optic.ceiling
#print axioms Kasumi.Buried.Moment.Higher.Optic.later
#print axioms Kasumi.Buried.Moment.Higher.Optic.climbed
#print axioms Kasumi.Buried.Moment.Higher.Optic.levelled
