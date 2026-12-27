import PressureWorkWhole

/-! The operator and every unscaled numerator are integral once the weight denominators are cleared. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)

variable {M L a b : ℝ} (hM : 0 < M) (hL : 0 < L) (ha : 0 < a) (hb : 0 < b)
  (p : Vec V)

variable (e : Encoded V) (hd : 0 < e.den) (hr : 0 < productRD e)
  (hc : 0 < curvature g e M)

open ExactCG

def Cleared (M : ℝ) := IntegralVec (M • g.w) ∧ IntegralVec (M • g.s)
def IntegerCode := IntegralVec e.x ∧ IntegralVec e.r ∧ IntegralVec e.d ∧ Whole e.den

omit [Fintype V] in
theorem integer_net {x : Vec E} (hx : IntegralVec x) : IntegralVec (B g x) := by
  intro i
  rw [net]
  apply whole_sum
  intro k
  refine whole_mul ?_ (hx k)
  unfold degreeWeight
  apply whole_sub <;> split_ifs <;> first | exact whole_zero | exact whole_one

variable (hw : Cleared g M) (hi : IntegerCode e)

include hw
omit [Fintype V] in
theorem action_integral {x : Vec V} (hx : IntegralVec x) : IntegralVec (M • A g x) := by
  rw [applyA,smul_add,←map_smul]
  apply lattice_add
  · apply integer_net
    intro k
    rw [Pi.smul_apply,smul_eq_mul,mem_J,grad,←mul_assoc]
    exact whole_mul (hw.1 k) (whole_sub (hx _) (hx _))
  intro i
  rw [Pi.smul_apply,smul_eq_mul,mem_S,←mul_assoc]
  exact whole_mul (hw.2 i) (hx i)

include hi
theorem curvature_integral : Whole (curvature g e M) := by
  have h := lattice_dot hi.2.2.1 (action_integral g hw hi.2.2.1)
  rw [map_smul,smul_eq_mul] at h
  exact h

theorem undivided :
    Whole (curvature g e M*e.den) ∧
      IntegralVec (curvature g e M • e.x+productRD e • e.d) ∧
      IntegralVec (curvature g e M • e.r-productRD e • (M • A g e.d)) := by
  have hm := curvature_integral g e hw hi
  obtain ⟨hx,hr,hd,hn⟩ := hi
  have hp := lattice_dot hr hd
  exact ⟨whole_mul hm hn,lattice_add (lattice_smul hm hx) (lattice_smul hp hd),
    lattice_sub (lattice_smul hm hr) (lattice_smul hp (action_integral g hw hd))⟩

omit hw in
theorem direction_integral (hr : IntegralVec (nextR g e M a)) (hs : Whole (nextDen g e M a)) :
    IntegralVec ((nextDen g e M a*productRD e) • nextR g e M a+
      (e.den*dot V (nextR g e M a) (nextR g e M a)) • e.d) := by
  obtain ⟨_,hu,hd,hn⟩ := hi
  exact lattice_add (lattice_smul (whole_mul hs (lattice_dot hu hd)) hr)
    (lattice_smul (whole_mul hn (lattice_dot hr hr)) hd)

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.integer_net
#print axioms Kasumi.PressureWork.action_integral
#print axioms Kasumi.PressureWork.curvature_integral
#print axioms Kasumi.PressureWork.undivided
#print axioms Kasumi.PressureWork.direction_integral
