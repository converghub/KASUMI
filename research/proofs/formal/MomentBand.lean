import MomentOrder

/-! One more constraint costs at most one additional interior pressure even when the last derivative is only strictly convex. -/
noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {M : ℝ} (hn : 2≤N) (hd : Chain a N D)
    (hv : Strong a (D (N-1)))

theorem band_mem {x : Coords N} (h₁ : row x true=S.points) (h₂ : row x false=T.points)
    (hp : Pair N S T) (hm : |lastGap N S T| ≤ M) : x ∈ restricted a N M := by
  refine ⟨(feasible_iff _ _ _ h₁ h₂).mpr hp.matches',?_⟩
  change |weighted signs _ x| ≤ M
  rw [signed_sum,h₁,h₂]
  exact hm

include hn hd hv
theorem band_support (x : Coords N) (hx : x ∈ restricted a N M)
    (h : IsMaxOn (weighted signs (D 0)) (restricted a N M) x) :
    small N (from_row x hx.1 true) (from_row x hx.1 false) := by
  apply size hn (by omega) hd (strong_cap hv) x hx.1.1 rfl rfl
  apply Or.inr
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [nearby a x hx.1.1] with y hy he
  simp only [Set.mem_setOf_eq,Function.comp_apply,Stationary.fix] at he ⊢
  exact h (restricted_move x hx (by omega) (keep a x y) hy he)

theorem band_maximum (hp : Pair N S T) (hm : |lastGap N S T| ≤ M) :
    ∃ A B : Train a, Pair N A B ∧ |lastGap N A B| ≤ M ∧
      diff D S T ≤ diff D A B ∧ small N A B := by
  obtain ⟨x,h₁,h₂⟩ := as_coordinates S T hp.left hp.right
  have hx := band_mem h₁ h₂ hp hm
  obtain ⟨y,hy,hmax⟩ := (compact_restricted a N M).exists_isMaxOn ⟨x,hx⟩
    ((regular hn hd).mono fun _ hy => hy.1)
  let A := from_row y hy.1 true
  let B := from_row y hy.1 false
  refine ⟨A,B,as_pair y hy.1,?_,?_,band_support hn hd hv y hy hmax⟩
  · rw [show lastGap N A B = _ from last_defect a N y hy.1]
    exact hy.2
  rw [←objective_read h₁ h₂,←objective_read (u:=y) (S:=A) (T:=B) rfl rfl]
  exact hmax hx

theorem is_maximum (hp : Pair N S T) (hm : |lastGap N S T| ≤ M)
    (h : ∀ A B : Train a, Pair N A B → |lastGap N A B| ≤ M → diff D A B ≤ diff D S T) :
    small N S T := by
  obtain ⟨x,h₁,h₂⟩ := as_coordinates S T hp.left hp.right
  have hx := band_mem h₁ h₂ hp hm
  have he : IsMaxOn (weighted signs (D 0)) (restricted a N M) x := by
    intro y hy
    change weighted signs (D 0) y ≤ weighted signs (D 0) x
    rw [objective_read h₁ h₂,objective_read (u:=y) (S:=from_row y hy.1 true)
      (T:=from_row y hy.1 false) rfl rfl]
    apply h _ _ (as_pair y hy.1)
    rw [last_defect a N y hy.1]
    exact hy.2
  have hs := band_support hn hd hv x hx he
  unfold small at hs
  rw [←show S.points=(from_row x hx.1 true).points from h₁.symm,
      ←show T.points=(from_row x hx.1 false).points from h₂.symm] at hs
  exact hs

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.band_mem
#print axioms Kasumi.Buried.Moment.band_support
#print axioms Kasumi.Buried.Moment.band_maximum
#print axioms Kasumi.Buried.Moment.is_maximum
