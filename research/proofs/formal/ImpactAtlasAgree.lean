import ImpactAtlasSources

/-! Equality of volume and face data on their visible sets suffices even
for Borel probes. The converse will use only compact C¹ tests. -/
noncomputable section
namespace Kasumi.Impact.Atlas
open Coupled MeasureTheory Set Filter
open scoped Topology

open Function

variable {α : Type} {g : Graph} {l r p : Patch α} {A : Set X}
    {V W : α → Scalar} {F G : Edge α → ℝ} {φ : Scalar}

theorem bulk_iff {P : α → X → Prop} :
    OnBulk P (.split g l r) A ↔ OnBulk P l (A ∩ side g (-1)) ∧ OnBulk P r (A ∩ side g 1) := by
  constructor
  · intro h
    constructor
    · filter_upwards [h] with x hx
      rintro ⟨hxA,hxg⟩
      have ht : level g x < 0 := by simpa [side] using hxg
      simpa only [select,if_pos ht.le] using hx hxA
    filter_upwards [h] with x hx
    rintro ⟨hxA,hxg⟩
    have ht : 0 < level g x := by simpa [side] using hxg
    simpa only [select,if_neg (not_le.mpr ht)] using hx hxA
  rintro ⟨h₁,h₂⟩
  filter_upwards [h₁,h₂,full g] with x hl hr hx ha
  rw [select]
  rcases lt_or_gt_of_ne hx with h|h
  · rw [if_pos h.le]
    exact hl ⟨ha,by simpa [side] using h⟩
  rw [if_neg (not_le.mpr h)]
  exact hr ⟨ha,by simpa [side] using h⟩

def EqualData (V W : α → Scalar) (F G : Edge α → ℝ) (p : Patch α) (A : Set X) :=
  OnBulk (fun a x => V a x = W a x) p A ∧ OnEdges (fun e => F e = G e) p A

def SameProbes (V W : α → Scalar) (F G : Edge α → ℝ) (p : Patch α) (A : Set X) :=
  ∀ φ, Test φ → tsupport φ ⊆ A → account V F p φ = account W G p φ

theorem equal_split : EqualData V W F G (.split g l r) A ↔
    EqualData V W F G l (A ∩ side g (-1)) ∧ EqualData V W F G r (A ∩ side g 1) ∧
    ∀ᵐ y ∂volume, face g y ∈ A → F (meet g l r y) = G (meet g l r y) := by
  unfold EqualData
  rw [bulk_iff,OnEdges]
  tauto

theorem account_congr (h : EqualData V W F G p A) (hs : support φ ⊆ A) :
    account V F p φ = account W G p φ := by
  induction p generalizing A φ with
  | leaf a =>
    apply integral_congr_ae
    filter_upwards [h.1] with x hx
    by_cases ha : x ∈ A
    · exact congrArg (· * φ x) (hx ha)
    simp only [if_outside hs ha,mul_zero]
  | split g l r hl hr =>
    rw [equal_split] at h
    rw [account,account,splice,splice,hl h.1 (inside hs),hr h.2.1 (inside hs)]
    congr 1
    apply integral_congr_ae
    filter_upwards [h.2.2] with y hy
    by_cases he : face g y ∈ A
    · simp only [comp_apply,hy he]
    simp only [if_outside hs he,mul_zero]

theorem account_empty (V : α → Scalar) (F : Edge α → ℝ) (p : Patch α) :
    account V F p 0 = 0 := by
  induction p with
  | leaf a => simp [account,volumeTerm]
  | split g l r hl hr => simp [account,splice,hl,hr,area]

theorem test_left (V : α → Scalar) (F : Edge α → ℝ) (l r : Patch α)
    (hs : support φ ⊆ side g (-1)) :
    account V F (.split g l r) φ = account V F l φ := by
  have ha : (side g (-1)).indicator φ = φ := by
    ext x
    by_cases h : x ∈ side g (-1)
    · exact indicator_of_mem h _
    rw [indicator_of_not_mem h,if_outside hs h]
  have hb : (side g 1).indicator φ = 0 := by
    ext x
    by_cases h : x ∈ side g 1
    · have hp : 0 < level g x := by simpa [side] using h
      rw [indicator_of_mem h,if_outside hs (by simpa [side] using hp.le)]
      rfl
    exact indicator_of_not_mem h _
  have he (y : Vec) : φ (face g y) = 0 := if_outside hs (by simp [side,level_face])
  simp only [account,splice,ha,hb,account_empty,area,he,mul_zero,integral_zero,add_zero]

theorem test_right (V : α → Scalar) (F : Edge α → ℝ) (l r : Patch α)
    (hs : support φ ⊆ side g 1) :
    account V F (.split g l r) φ = account V F r φ := by
  have ha : (side g 1).indicator φ = φ := by
    ext x
    by_cases h : x ∈ side g 1
    · exact indicator_of_mem h _
    rw [indicator_of_not_mem h,if_outside hs h]
  have hb : (side g (-1)).indicator φ = 0 := by
    ext x
    by_cases h : x ∈ side g (-1)
    · have hp : level g x < 0 := by simpa [side] using h
      rw [indicator_of_mem h,if_outside hs (by simpa [side] using hp.le)]
      rfl
    exact indicator_of_not_mem h _
  have he (y : Vec) : φ (face g y) = 0 := if_outside hs (by simp [side,level_face])
  simp only [account,splice,ha,hb,account_empty,area,he,mul_zero,integral_zero,zero_add,add_zero]

end Kasumi.Impact.Atlas
#print axioms Kasumi.Impact.Atlas.bulk_iff
#print axioms Kasumi.Impact.Atlas.equal_split
#print axioms Kasumi.Impact.Atlas.account_congr
#print axioms Kasumi.Impact.Atlas.account_empty
#print axioms Kasumi.Impact.Atlas.test_left
#print axioms Kasumi.Impact.Atlas.test_right
