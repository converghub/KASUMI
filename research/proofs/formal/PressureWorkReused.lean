import PressureWorkTransfer

/-! Reusing the old pressure and face pair after a storage increase admits an explicit nonnegative discount. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)
variable {u f h : Vec E} {p q t : Vec V}
  (cert : Valid g p f h t) (hq : Solves g u q)

variable (k : Mesh V E) (hs : SameLayout g k) (hw : g.w=k.w)
  (hm : ∀ i, g.s i ≤ k.s i)

def discount (p t : Vec V) :=
  ∑ i, (g.s i*(k.s i-g.s i)/k.s i)*((p+t) i)^2

include hm
omit [Fintype E] in
theorem discount_nn (p t : Vec V) : 0 ≤ discount g k p t :=
  sum_nonneg fun i _ => mul_nonneg
    (div_nonneg (mul_nonneg (g.nn i) (sub_nonneg.mpr (hm i))) (k.nn i)) (sq_nonneg _)

omit [Fintype E] in
theorem cell_transfer_cost (p t : Vec V) :
    sqN k.s (transferCell g k p t p)+discount g k p t=
      sqN g.s t+sqN (k.s-g.s) p := by
  simp only [sq_sum,discount,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [transferCell,absorb,mem_S,Pi.sub_apply,Pi.add_apply]
  by_cases h₁ : k.s i=0
  · simp [h₁,le_antisymm ((hm i).trans_eq h₁) (g.nn i)]
  field_simp
  ring

include hs hw
theorem transfer_cost (u f h : Vec E) (p t : Vec V) :
    cost k u p f h (transferCell g k p t p)+discount g k p t =
      cost g u p f h t+sqN (k.s-g.s) p := by
  have hd : defect k u p f=defect g u p f := by rw [defect,defect,same_J g k hs hw]
  have hr : R g=R k := by funext; rw [R,R,hw]
  rw [cost,cost,hd,hr,add_assoc,cell_transfer_cost g k hm,add_assoc]

include cert in
theorem reuse (hq : Solves k u q) :
    energy k (p-q)+discount g k p t ≤ cost g u p f h t+sqN (k.s-g.s) p := by
  rw [←transfer_cost g k hs hw hm]
  exact add_le_add_right (bounds_both k (transfer_up g cert k hs hm) hq).1 _

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.discount_nn
#print axioms Kasumi.PressureWork.cell_transfer_cost
#print axioms Kasumi.PressureWork.transfer_cost
#print axioms Kasumi.PressureWork.reuse
