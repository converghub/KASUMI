import release_medium
import release_rises

/-! One well-defined solution of the matching equation per branch.
The order is strict even for arbitrarily close intermediate strains. -/
noncomputable section
namespace Kasumi.Release
open Kasumi.Transmission Set

abbrev Branch := { y : ℝ // y = x ∨ y ∈ Icc 0.6 0.601 }
def direct : Branch := ⟨x,Or.inl rfl⟩
def split (y : ℝ) (hy : y ∈ Icc 0.6 0.601) : Branch := ⟨y,Or.inr hy⟩

theorem zone (b : Branch) : b.val ∈ Icc 0.6 0.68 := by
  rcases b.property with h | h
  · rw [h]; norm_num [x]
  · exact ⟨h.1,by linarith only [h.2]⟩

theorem branch_neq {y : ℝ} (hy : y ∈ Icc 0.6 0.601) : y ≠ x := by
  unfold x
  linarith only [hy.2]

theorem root_unique (b : Branch) : ∃! z : ℝ, z ∈ Icc 0.978 0.982 ∧ mismatch b.val z = 0 := by
  obtain ⟨hl,hr⟩ : 0 < mismatch b.val 0.978 ∧ mismatch b.val 0.982 < 0 := by
    rcases b.property with h | h
    · rw [h]; exact direct_sign
    · exact split_sign h
  have hc : ContinuousOn (mismatch b.val) (Icc 0.978 0.982) := by
    intro z hz
    have hb : 0 < b.val := by linarith only [(zone b).1]
    have hz' := (post hz).1.1
    have hp : P z ≠ 0 := (zero_lt_one.trans (post hz).2.1).ne'
    have h : ContinuousAt P z := by unfold P; fun_prop (disch := positivity)
    apply ContinuousAt.continuousWithinAt
    unfold mismatch D liquid
    have hs : ContinuousAt (S b.val) z := by unfold S; fun_prop (disch := positivity)
    fun_prop (disch := assumption)
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc' (by norm_num : (0.978:ℝ) ≤ 0.982) hc
    (show (0:ℝ) ∈ Icc (mismatch b.val 0.982) (mismatch b.val 0.978) from ⟨hr.le,hl.le⟩)
  exact ⟨z,⟨hz,he⟩,fun _ h => (mismatch_falls (zone b)).injOn h.1 hz (h.2.trans he.symm)⟩

def root (b : Branch) : ℝ := (root_unique b).exists.choose

theorem bracket (b : Branch) : root b ∈ Icc 0.978 0.982 :=
  (root_unique b).exists.choose_spec.1

theorem matched (b : Branch) : mismatch b.val (root b) = 0 :=
  (root_unique b).exists.choose_spec.2

theorem root_strict : StrictMono root := by
  intro a b hab
  have ht : a.val < b.val := hab
  have ha : a.val ∈ Icc 0.6 0.601 := by
    rcases a.property with h | h
    · exact (not_lt_of_ge (show b.val ≤ x from (zone b).2) (h.symm.trans_lt ht)).elim
    · exact h
  have h : mismatch a.val (root a) < mismatch b.val (root a) := by
    rcases b.property with hb | hb
    · rw [hb]
      exact mismatch_split_lt ha (bracket a) (split_speed ha (bracket a)).1
        (split_speed ha (bracket a)).2
    · exact split_rises (bracket a) ha hb ht
  apply lt_of_not_ge
  intro ho
  linarith only [h,(mismatch_falls (zone b)).antitoneOn (bracket b) (bracket a) ho,
    matched a,matched b]

def contactP (b : Branch) := P (root b)
def contactU (b : Branch) := -D (root b)

theorem pressure_strict : StrictAnti contactP := by
  intro a b h
  exact P_anti (show 0.6 ≤ root a by linarith only [(bracket a).1])
    (show 0.6 ≤ root b by linarith only [(bracket b).1]) (root_strict h)

theorem velocity_strict : StrictMono contactU :=
  fun a b h => neg_lt_neg (D_falls (bracket a) (bracket b) (root_strict h))

theorem motion_left (b : Branch) : contactU b < 0 := by
  unfold contactU
  rw [← water_jump (post (bracket b)).1]
  exact neg_neg_of_pos (jump_pos water le_rfl (post (bracket b)).2.1)

end Kasumi.Release
end
#print axioms Kasumi.Release.zone
#print axioms Kasumi.Release.branch_neq
#print axioms Kasumi.Release.root_unique
#print axioms Kasumi.Release.bracket
#print axioms Kasumi.Release.matched
#print axioms Kasumi.Release.root_strict
#print axioms Kasumi.Release.pressure_strict
#print axioms Kasumi.Release.velocity_strict
#print axioms Kasumi.Release.motion_left
