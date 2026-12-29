import ImpactReceiptGrid

/-! Exact range, smallest outward grid interval, and the loss of minimax
accuracy on that grid. Generation and search need not be trusted. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Receipt
open Set

variable {ι : Type*} {A : ι → Reading} {l r : ι}
  {Eligible : (Plane → ℝ) → Prop} {L H : ℝ} {e : ℤ} {g h : Grid}

/-- Grid numbers refer to heat per unit mass. -/
structure Report (A : ι → Reading) (l r : ι) (Eligible : (Plane → ℝ) → Prop)
    (L H : ℝ) (e : ℤ) (g h : Grid) : Prop where
  shock : Compressive A l r
  solution : Range A l r Eligible L H
  low : Bracket ((A r).U-H) e g
  high : Bracket ((A r).U-L) e h

def Covers (A : ι → Reading) (l r : ι) (Eligible : (Plane → ℝ) → Prop)
    (x y : ℝ) :=
  ∀ F, Eligible F → Reads A F → dissipation A l r F ∈ Icc x y

theorem covers_iff (hR : Range A l r Eligible L H) (x y : ℝ) :
    Covers A l r Eligible x y ↔ x ≤ (A r).U-H ∧ (A r).U-L ≤ y := by
  have ho := sub_le_sub_left hR.ordered (A r).U
  have hc := spread_closure ho
  constructor
  · intro hh
    have hi : spread ((A r).U-H) ((A r).U-L) ⊆ Icc x y := by
      intro v hv
      obtain ⟨F,hF,hr,rfl⟩ := (heat_values hR v).mpr hv
      exact hh F hF hr
    have hs := closure_minimal hi isClosed_Icc
    rw [hc] at hs
    exact ⟨(hs (left_mem_Icc.mpr ho)).1,(hs (right_mem_Icc.mpr ho)).2⟩
  rintro ⟨hx,hy⟩ F hF hr
  exact Icc_subset_Icc hx hy (hc.subset (subset_closure
    ((heat_values hR _).mp ⟨F,hF,hr,rfl⟩)))

theorem smallest (hr : Report A l r Eligible L H e g h) (i j : ℤ) :
    Covers A l r Eligible (value e i) (value e j) ↔ i ≤ g.left ∧ h.right ≤ j := by
  rw [covers_iff hr.solution,bracket_left hr.low,bracket_right hr.high]

theorem guaranteed (hr : Report A l r Eligible L H e g h) :
    let a := value e g.left
    let b := value e h.right
    (∀ F, Eligible F → Reads A F → |dissipation A l r F - (a+b)/2| ≤ (b-a)/2) ∧
      (H-L)/2 ≤ (b-a)/2 ∧ (b-a)/2 < (H-L)/2 + value e 1 := by
  dsimp only
  have hc := (smallest hr g.left h.right).mpr ⟨le_rfl,le_rfl⟩
  have hb := (covers_iff hr.solution _ _).mp hc
  refine ⟨fun F hF ha => ?_,by linarith [hb.1,hb.2],?_⟩
  · obtain ⟨hx,hy⟩ := hc F hF ha
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  linarith only [(bracket_tight hr.low).1,(bracket_tight hr.high).2]

theorem sharp (hr : Report A l r Eligible L H e g h) (guess radius : ℝ) :
    (∀ F, Eligible F → Reads A F → |dissipation A l r F - guess| ≤ radius) ↔
    |(A r).U-(L+H)/2-guess| + (H-L)/2 ≤ radius := by
  simpa using work_heat hr.solution 0 1 guess radius

end Kasumi.Impact.Envelope.Receipt
#print axioms Kasumi.Impact.Envelope.Receipt.covers_iff
#print axioms Kasumi.Impact.Envelope.Receipt.smallest
#print axioms Kasumi.Impact.Envelope.Receipt.guaranteed
#print axioms Kasumi.Impact.Envelope.Receipt.sharp
