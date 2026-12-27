import CaseForceDual

/-! A second write occurs when the stored predictor is subtracted before
lifting the already rounded face flux. No assumption on the write model. -/
noncomputable section
namespace Kasumi.CaseForce
open Kasumi.PressureWork Kasumi.WallLedger
variable {V E : Type*} [Fintype V] [Fintype E] (g : Mesh V E)

def shift (f : Reading E) (offset : ℝ) : Reading E :=
  ⟨f.value+offset,f.base+offset,f.response⟩

theorem adjust (r : Reading E) {h : Vec E} (hf : consistent g h r) (t : ℝ) :
    consistent g h (shift r t) := by
  unfold consistent at *
  simp only [shift,hf]
  ring

def transfer (u v delta l : Vec E) := dot E l (delta-(v-u))

omit [Fintype V] in
theorem transfer_value (u v delta l w : Vec E) :
    dot E l (u+delta-w) = dot E l (v-w)+transfer u v delta l := by
  simp only [map_sub,map_add,transfer]
  ring

theorem lift_effect (h q u v l m delta : Vec E) (z : Vec V)
    (hd : B g m=B g (W g l)-B g (J g z))
    (reaction : Vec E → ℝ) (hl : ∀ x y, reaction x-reaction y = dot E l (x-y)) :
    consistent g h
      ⟨reaction delta-reaction (target g q h-u),
       (linear g q h v l m z).base+transfer u v delta l,m⟩ := by
  rw [hl,show delta-(target g q h-u)=u+delta-target g q h by abel,transfer_value]
  exact adjust g _ (linear_read g q h v l m z hd) _

omit [Fintype V] in
theorem translated_sign (a b x t : ℝ) (h : a ≤ x ∧ x ≤ b) (ha : 0 < a)
    (hb : b+t < 0) : 0 < x ∧ x+t < 0 := by
  constructor <;> linarith

theorem identity_pair {r s : Reading E} {h : Vec E}
    (hr : consistent g h r) (hs : consistent g h s) (a b : ℝ)
    (zero : a • r.response + b • s.response=0) :
    a*r.value+b*s.value = a*r.base+b*s.base :=
  exact_contrast g (combine g hr hs a b) zero

end Kasumi.CaseForce
#print axioms Kasumi.CaseForce.adjust
#print axioms Kasumi.CaseForce.transfer_value
#print axioms Kasumi.CaseForce.lift_effect
#print axioms Kasumi.CaseForce.translated_sign
#print axioms Kasumi.CaseForce.identity_pair
