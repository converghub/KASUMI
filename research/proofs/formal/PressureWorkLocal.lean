import PressureWorkDictionary
import PressureWorkFallback

/-! Local conservative directions for a rectangular plaquette and for a face joining two active cells. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)

def pulse (e : E) : Vec E := fun k => if e=k then 1 else 0
def loop4 (a b c d : E) := pulse a+pulse b-pulse c-pulse d

omit [Fintype V] in
theorem pulse_row (e : E) (i : V) : B g (pulse e) i=degreeWeight g e i := by
  simp [net,pulse,mul_ite]

omit [Fintype V] in
theorem rectangle {a b c d : E}
    (h₁ : g.src a=g.src d) (h₂ : g.dst a=g.src b)
    (h₃ : g.dst b=g.dst c) (h₄ : g.dst d=g.src c) :
    B g (loop4 a b c d)=0 := by
  funext i
  simp only [loop4,map_sub,map_add,Pi.add_apply,Pi.sub_apply,pulse_row,degreeWeight,
    h₁,h₂,h₃,h₄,Pi.zero_apply]
  ring

omit [Fintype V] in
theorem edge_swap (e : E) (h₁ : 0 < g.s (g.src e)) (h₂ : 0 < g.s (g.dst e)) :
    load g (pulse e,-absorb g (B g (pulse e)))=0 := by
  have hs : CanAbsorb g (B g (pulse e)) := by
    intro i he
    have hn : g.src e ≠ i := fun h => h₁.ne' (h.symm ▸ he)
    have hm : g.dst e ≠ i := fun h => h₂.ne' (h.symm ▸ he)
    simp [pulse_row,degreeWeight,hn,hm]
  rw [load_apply,map_neg,(absorb_iff ..).mp hs,add_neg_cancel]

variable {I : Type*} [Fintype I] {x : I → Joint V E}
  (hx : ∀ i, load g (x i)=0)

include hx in
omit [Fintype V] in
theorem add_closed (a : Vec I) : load g (synth x a)=0 := by
  rw [synthesis,map_sum]
  simp only [map_smul,hx,smul_zero,sum_const_zero]

variable {z : Joint V E} {u : Vec E} {p : Vec V} (hz : Carries g u p z)

include hx hz in
omit [Fintype V] in
theorem dictionary_valid (a : Vec I) : Carries g u p (z-synth x a) := by
  rw [Carries,map_sub,add_closed g hx,sub_zero]
  exact hz

theorem fit_saving (x : I → Joint V E) (z : Joint V E) :
    square g (z-synth x (fit g x z))+square g (synth x (fit g x z))=square g z := by
  simpa using (projection_error g x z 0).symm

theorem direction_saving (z x : Joint V E) (hp : 0 < square g x) (r : ℝ) :
    square g (z-r • x)+pair g z x^2/square g x =
    square g z + square g x*(r-pair g z x/square g x)^2 := by
  rw [square_sub,square_scalar,map_smul,smul_eq_mul]
  field_simp
  ring

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.pulse_row
#print axioms Kasumi.PressureWork.rectangle
#print axioms Kasumi.PressureWork.edge_swap
#print axioms Kasumi.PressureWork.add_closed
#print axioms Kasumi.PressureWork.dictionary_valid
#print axioms Kasumi.PressureWork.fit_saving
#print axioms Kasumi.PressureWork.direction_saving
