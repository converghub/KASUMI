import ImpactDiffuseFrontRank

/-!
Every open region of state space touching the mixed curve contains an arbitrarily small
lateral band that cannot be inferred from the adaptive record, even with the external material
fixed.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Calorimetry

theorem packing (n : ℕ) (u v : ℝ) (hv : u < v) :
    ∃ a b : Fin n → ℝ, (∀ j, u < a j ∧ a j < b j ∧ b j < v) ∧
      Pairwise (fun j k => Disjoint (Icc (a j) (b j)) (Icc (a k) (b k))) := by
  let q := (v-u)/(2*n+1)
  have hq : 0 < q := div_pos (sub_pos.mpr hv) (by positivity)
  have he : (2*n+1 : ℝ)*q = v-u := mul_div_cancel₀ _ (by positivity)
  let a (j : Fin n) := u+(2*(j.val:ℝ)+1)*q
  let b (j : Fin n) := u+(2*(j.val:ℝ)+2)*q
  have hs (j k : Fin n) (h : j < k) : Disjoint (Icc (a j) (b j)) (Icc (a k) (b k)) := by
    have hj : (j.val:ℝ)+1 ≤ k.val := by exact_mod_cast (show j.val+1 ≤ k.val from h)
    have ht : b j < a k := add_lt_add_left
      (mul_lt_mul_of_pos_right (by linarith only [hj] : 2*(j.val:ℝ)+2 < 2*(k.val:ℝ)+1) hq) _
    exact disjoint_left.mpr (fun _ h₁ h₂ => (not_le.mpr ht) (h₂.1.trans h₁.2))
  refine ⟨a,b,fun j => ?_,fun j k h => ?_⟩
  · have hj : (j.val:ℝ)+1 ≤ n := by exact_mod_cast j.isLt
    have hb : 2*(j.val:ℝ)+2 < 2*n+1 := by linarith only [hj]
    refine ⟨lt_add_of_pos_right _ (by positivity),add_lt_add_left
      (mul_lt_mul_of_pos_right (by linarith : 2*(j.val:ℝ)+1 < 2*(j.val:ℝ)+2) hq) _,?_⟩
    dsimp only [b]
    linarith only [he,mul_lt_mul_of_pos_right hb hq]
  exact (lt_or_gt_of_ne h).elim (hs j k) (fun hk => (hs k j hk).symm)

variable {D : Regime} (P : Protocol (experiment D)) {V : Set Plane}

theorem localized (hv : IsOpen V) (u v : ℝ) (h : u < v) (ht : MapsTo (hiddenState D) (Ioo u v) V) :
    ∃ a b : ℝ, u < a ∧ a < b ∧ b < v ∧ ¬ accessible P (differential D a b) V := by
  obtain ⟨a,b,hw,hd⟩ := packing ((windows P).length+1) u v h
  have hu (j) : arc D (a j) (b j) ⊆ V :=
    image_subset_iff.mpr fun _ hz => ht (Icc_subset_Ioo (hw j).1 (hw j).2.2 hz)
  have hn : ¬ ∀ j, accessible P (differential D (a j) (b j)) V := fun hm =>
    (Nat.not_succ_le_self _) (patch_bound P a b hv hu (fun j => (hw j).2.1) hd hm)
  obtain ⟨j,hj⟩ := not_forall.mp hn
  exact ⟨a j,b j,(hw j).1,(hw j).2.1,(hw j).2.2,hj⟩

theorem nearby (hv : IsOpen V) (y ε : ℝ) (hy : hiddenState D y ∈ V) (hε : 0 < ε) :
    ∃ a b : ℝ, y < a ∧ a < b ∧ b < y+ε ∧ arc D a b ⊆ V ∧
      ¬ accessible P (differential D a b) V := by
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp ((hv.preimage (hidden_continuous D)).mem_nhds hy)
  have hc : MapsTo (hiddenState D) (Ioo y (y+min ε δ)) V := by
    intro z hz
    apply hd
    rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hz.1)]
    linarith only [hz.2,min_le_right ε δ]
  obtain ⟨a,b,ha,hab,hb,hn⟩ := localized P hv y _ (lt_add_of_pos_right _ (lt_min hε hδ)) hc
  exact ⟨a,b,ha,hab,hb.trans_le (add_le_add_left (min_le_left _ _) _),
    image_subset_iff.mpr (fun _ hz => hc (Icc_subset_Ioo ha hb hz)),hn⟩

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.packing
#print axioms Kasumi.Impact.Atlas.DiffuseFront.localized
#print axioms Kasumi.Impact.Atlas.DiffuseFront.nearby
