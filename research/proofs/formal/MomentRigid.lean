import MomentOrder

noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}
variable (ha : a.lo < a.hi) (hN : 2≤N) (hd : Chain a N D)
    (hf : StrictAntiOn (D (N-1)) (Ioo a.lo a.hi))
include ha hN hd hf

theorem rigid (hp : Pair N S T) (he : diff D S T = extremum a N D) :
    S.points.Perm (ringTrain a N 0).points ∧ T.points.Perm (ringTrain a N Real.pi).points := by
  have hv := positive_extremum ha hN hd hf
  have hs : inverse T < inverse S := by
    by_contra! hh
    have hk := (comparison ha hN hd hf (swapped hp) hh).1
    rw [diff_swap,he] at hk
    linarith only [hv,hk]
  obtain ⟨x,h₁,h₂⟩ := as_coordinates S T hp.left hp.right
  have hx := ordered_mem h₁ h₂ hN hp hs.le
  have hl := (signed_level h₁ h₂ hN hp).1.mpr hs
  have hw : IsMaxOn (weighted signs (D 0)) (orderedSet a N) x := by
    intro y hy
    have hb := as_pair y hy.1
    have hg := (signed_level (u:=y) rfl rfl hN hb).2.mp hy.2
    change weighted signs (D 0) y ≤ weighted signs (D 0) x
    rw [objective_read h₁ h₂,he,objective_read (u:=y) (S:=from_row y hy.1 true)
      (T:=from_row y hy.1 false) rfl rfl]
    exact (comparison ha hN hd hf hb hg).2
  have hu := optimal_ordered hN hd (anti_cap hf) x hx hl (.inr hw)
  have hu' : small (N-1) S T := by
    unfold small at hu
    rw [←show S.points=(from_row x hx.1 true).points from h₁.symm,
        ←show T.points=(from_row x hx.1 false).points from h₂.symm] at hu
    exact hu
  obtain ⟨hl,hr⟩ := ring_case ha hN hp hs hu'
  exact ⟨perm_of_eq hl,perm_of_eq hr⟩

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.rigid
