import PressureWorkStoragePath

/-! Transport a balanced reconstruction across arbitrary pressure, load, weight and storage changes on the same layout. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)
variable {u f h : Vec E} {p q t : Vec V}
  (cert : Valid g p f h t) (hq : Solves g u q)

variable (k : Mesh V E) (hs : SameLayout g k)
def transferCell (p t z : Vec V) := absorb k (S g (p+t))-z
def transferFace (f h y : Vec E) := h+(y-f)

include cert hs
omit [Fintype V] in
theorem transferable (y : Vec E) (z : Vec V) :
    (∃ h', Valid k z y (transferFace f h y) h') ↔
      CanAbsorb k (S g (p+t)) := by
  have he : B k (y-transferFace f h y) = S g (p+t) := by
    rw [←common_B g k hs,transferFace,show y-(h+(y-f))=f-h by abel,
      (rebuild ..).mp cert]
  constructor
  · rintro ⟨a,ha⟩ i hi
    rw [←he,(rebuild ..).mp ha,mem_S,hi,zero_mul]
  intro hc
  exact ⟨transferCell g k p t z,(rebuild ..).mpr (by
    rw [he,transferCell,add_sub_cancel,(absorb_iff ..).mp hc])⟩

omit [Fintype V] in
theorem transfer_valid (y : Vec E) (z : Vec V) (hc : CanAbsorb k (S g (p+t))) :
    Valid k z y (transferFace f h y) (transferCell g k p t z) := by
  rw [rebuild,←common_B g k hs,transferFace,show y-(h+(y-f))=f-h by abel,
    (rebuild ..).mp cert,transferCell,add_sub_cancel,(absorb_iff ..).mp hc]

omit cert hs in
omit [Fintype V] [Fintype E] in
theorem larger_storage (hm : ∀ i, g.s i ≤ k.s i) (p t : Vec V) :
    CanAbsorb k (S g (p+t)) := by
  intro i hi
  rw [mem_S,le_antisymm ((hm i).trans_eq hi) (g.nn i),zero_mul]

omit [Fintype V] in
theorem transfer_up (hm : ∀ i, g.s i ≤ k.s i) :
    Valid k p f h (transferCell g k p t p) := by
  simpa only [transferFace,sub_self,add_zero] using
    transfer_valid g cert k hs f p (larger_storage g k hm p t)

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.transferable
#print axioms Kasumi.PressureWork.transfer_valid
#print axioms Kasumi.PressureWork.larger_storage
#print axioms Kasumi.PressureWork.transfer_up
