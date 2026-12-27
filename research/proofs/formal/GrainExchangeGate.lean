import GrainExchangeMarker

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

variable {B C F : Type*} [Fintype B] [Fintype C] [Fintype F]
variable (a : Exchange B C F) (u : F → ℝ) (z : B → Motion)

/-! A failed marker is dropped in its entirety, including the reaction
on the rigid body. The loads still count the full proposed population.
Choosing all nonnegative margins maximizes the separable lower bound over
all binary masks. It need not maximize the actual energy loss. -/

variable (r : C → ℝ) (A : C → Point B → V)
def retain (keep : Point B → Bool) (i : C) (q : Point B) :=
  if keep q then A i q else 0
def acceptMask (q : Point B) :=
  decide (markerCharge a r A q / 2 ≤ markerWork a u z A q)
def accepted := retain A (acceptMask a u z r A)

omit [Fintype B] in
theorem retained_support (h : Supp a A) (keep : Point B → Bool) :
    Supp a (retain A keep) := by
  intro i q hi
  simp [retain,h i q hi]

omit [Fintype B] in
theorem retained_margin (keep : Point B → Bool) (q : Point B) :
    markerMargin a u z r (retain A keep) q =
      if keep q then markerMargin a u z r A q else 0 := by
  cases h : keep q <;>
    simp [markerMargin,markerWork,markerCharge,edgeCost,retain,h,cost,dot]

omit [Fintype B] in
theorem accept_iff (q : Point B) :
    acceptMask a u z r A q = true ↔ 0 ≤ markerMargin a u z r A q := by
  rw [acceptMask,decide_eq_true_eq,← marker_pays]
  rfl

omit [Fintype B] in
theorem accepted_margin (q : Point B) :
    markerMargin a u z r (accepted a u z r A) q = max 0 (markerMargin a u z r A q) := by
  rw [accepted,retained_margin]
  split
  · exact (max_eq_right ((accept_iff _ _ _ _ _ _).mp (by assumption))).symm
  · rename_i hh
    exact (max_eq_left (le_of_not_ge fun h => hh ((accept_iff _ _ _ _ _ _).mpr h))).symm

theorem mask_best (keep : Point B → Bool) :
    netMargin a u z r (retain A keep) ≤ netMargin a u z r (accepted a u z r A) := by
  unfold netMargin
  refine sum_le_sum ?_
  intro q _
  rw [accepted_margin,retained_margin]
  split
  · exact le_max_right _ _
  · exact le_max_left _ _

theorem mask_safe (hc : Closed a.grid u) (hr : Covers a r) (h : Supp a A)
    (keep : Point B → Bool) (ok : ∀ q, keep q = true → Pays a u z r A q) :
    let T := retain A keep
    0 ≤ depositLoss a u z T ∧ linearDrift a u z (columnSum T) (rowSum T) = 0 := by
  have hp (q) : Pays a u z r (retain A keep) q := by
    rw [marker_pays,retained_margin]
    split
    · exact (marker_pays _ _ _ _ _ _).mp (ok q (by assumption))
    · exact le_rfl
  obtain ⟨h₀,h₁,h₂⟩ := marker_certificate _ _ _ _ _ hc hr (retained_support _ _ h _) hp
  exact ⟨h₀.trans h₁,h₂⟩

theorem accepted_lower (hc : Closed a.grid u) (hr : Covers a r) (h : Supp a A) :
    let T := accepted a u z r A
    (∑ q, max 0 (markerMargin a u z r A q)) ≤ depositLoss a u z T := by
  dsimp only
  simp only [← accepted_margin a u z r A]
  exact marker_lower _ _ _ _ _ hc hr (retained_support _ _ h _)

theorem accepted_safe (hc : Closed a.grid u) (hr : Covers a r) (h : Supp a A) :
    let T := accepted a u z r A
    0 ≤ depositLoss a u z T ∧ linearDrift a u z (columnSum T) (rowSum T) = 0 :=
  mask_safe _ _ _ _ _ hc hr h _ fun q hq =>
    (marker_pays _ _ _ _ _ _).mpr ((accept_iff _ _ _ _ _ q).mp hq)

theorem accepted_strict (hc : Closed a.grid u) (hr : Covers a r) (h : Supp a A)
    (hp : ∃ q, 0 < markerMargin a u z r A q) :
    0 < depositLoss a u z (accepted a u z r A) := by
  obtain ⟨q,hq⟩ := hp
  exact lt_of_lt_of_le (sum_pos' (fun _ _ => le_max_left _ _)
    ⟨q,mem_univ _,lt_of_lt_of_le hq (le_max_right _ _)⟩) (accepted_lower a u z r A hc hr h)

theorem guarded_compare (hc : Closed a.grid u) (hr : Covers a r) (h : Supp a A)
    (keep : Point B → Bool) (workLo costHi : Point B → ℝ)
    (low : ∀ q, workLo q ≤ markerWork a u z A q)
    (high : ∀ q, markerCharge a r A q ≤ costHi q)
    (ok : ∀ q, keep q = true → costHi q / 2 ≤ workLo q) :
    let T := retain A keep
    0 ≤ depositLoss a u z T ∧ linearDrift a u z (columnSum T) (rowSum T) = 0 :=
  mask_safe _ _ _ _ _ hc hr h _ fun q hq =>
    (div_le_div_of_nonneg_right (high q) (by norm_num : (0:ℝ) ≤ 2)).trans
      ((ok q hq).trans (low q))

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.retained_support
#print axioms Kasumi.GrainExchange.retained_margin
#print axioms Kasumi.GrainExchange.accept_iff
#print axioms Kasumi.GrainExchange.accepted_margin
#print axioms Kasumi.GrainExchange.mask_best
#print axioms Kasumi.GrainExchange.mask_safe
#print axioms Kasumi.GrainExchange.accepted_lower
#print axioms Kasumi.GrainExchange.accepted_safe
#print axioms Kasumi.GrainExchange.accepted_strict
#print axioms Kasumi.GrainExchange.guarded_compare
