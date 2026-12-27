import MomentNonzero
import MomentPole
import MomentLinear

/-! A real-variable proof of orientation and a universal extremizer by a nonvanishing linear homotopy. -/
noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}
variable (ha : a.lo < a.hi) (hN : 2≤N) (hd : Chain a N D)
    (hf : StrictAntiOn (D (N-1)) (Ioo a.lo a.hi))
include ha hN hd hf

theorem positive_extremum : 0<extremum a N D := by
  by_contra! h
  have h₀ := split_positive a N (by omega) ha
  let r := -extremum a N D / splitRate a N
  have hr : 0≤r := div_nonneg (neg_nonneg.mpr h) h₀.le
  have hx := extremum_ne ha hN (join_chain hd (pole_chain a N) 1 r)
    (anti_cap (anti_sum hr hf (pole_anti ..)))
  apply hx
  rw [join_ring,pole_value hN,one_mul]
  unfold r
  rw [div_mul_cancel₀ _ h₀.ne',add_neg_cancel]

theorem comparison (hp : Pair N S T) (hs : inverse T ≤ inverse S) :
    diff D S T ∈ Icc 0 (extremum a N D) := by
  have h := trapped ha hN hd (anti_cap hf) hp hs
  have hh := (positive_extremum ha hN hd hf).le
  rwa [min_eq_left hh,max_eq_right hh] at h

theorem universal (hp : Pair N S T) : |diff D S T|≤extremum a N D := by
  rcases le_total (inverse T) (inverse S) with hs|hs
  · have h := comparison ha hN hd hf hp hs
    rw [abs_of_nonneg h.1]
    exact h.2
  have h := comparison ha hN hd hf (swapped hp) hs
  rw [←abs_neg,←diff_swap D S T,abs_of_nonneg h.1]
  exact h.2

theorem sign_strict (hp : Pair N S T) (hs : inverse T < inverse S) : 0<diff D S T := by
  obtain ⟨x,h₁,h₂⟩ := as_coordinates S T hp.left hp.right
  have hx := ordered_mem h₁ h₂ hN hp hs.le
  have hl := (signed_level h₁ h₂ hN hp).1.mpr hs
  by_contra! hh
  have he : IsMinOn (weighted signs (D 0)) (orderedSet a N) x := by
    intro y hy
    have hb := as_pair y hy.1
    have hg := (signed_level (u:=y) rfl rfl hN hb).2.mp hy.2
    have h := comparison ha hN hd hf hb hg
    change weighted signs (D 0) x ≤ weighted signs (D 0) y
    rw [objective_read h₁ h₂,objective_read (u:=y) (S:=from_row y hy.1 true)
      (T:=from_row y hy.1 false) rfl rfl]
    exact hh.trans h.1
  have hu := optimal_ordered hN hd (anti_cap hf) x hx hl (.inl he)
  have hu' : small (N-1) S T := by
    unfold small at hu
    rw [←show S.points=(from_row x hx.1 true).points from h₁.symm,
        ←show T.points=(from_row x hx.1 false).points from h₂.symm] at hu
    exact hu
  rw [ring_objective ha hN hp hs hu'] at hh
  exact not_le_of_gt (positive_extremum ha hN hd hf) hh

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.positive_extremum
#print axioms Kasumi.Buried.Moment.comparison
#print axioms Kasumi.Buried.Moment.universal
#print axioms Kasumi.Buried.Moment.sign_strict
