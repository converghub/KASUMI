import PressureWorkStoragePath

/-! A connected two-cell graph attains the factor 1/4 in both inequalities. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical

def twoCell (a : ℝ) (ha : 0 ≤ a) : Mesh Bool Unit where
  src := fun _ => false
  dst := fun _ => true
  w := fun _ => 1
  s := fun _ => a
  pos := fun _ => one_pos
  nn := fun _ => ha

def alternating (a : ℝ) : Vec Bool := fun i => if i then a else -a

theorem two_load {s : ℝ} (hs : 0 ≤ s) (a : ℝ) (ha : (2+s)*a=2) :
    Solves (twoCell s hs) (fun _ => 2) (alternating a) := by
  rw [Solves,applyA]
  funext i
  cases i <;> norm_num [Pi.add_apply,net,mem_S,mem_J,degreeWeight,grad,twoCell,
    alternating] <;> linarith only [ha]

theorem sharp_storage :
    let g := twoCell 0 le_rfl
    let k := twoCell 2 zero_le_two
    let x := alternating 1
    let y := alternating (1/2)
    let u : Vec Unit := fun _ => 2
    Solves g u x ∧ Solves k u y ∧ energy g (x-y)=1 ∧
    sqN (R g) (corrected g u x-corrected k u y)=1 ∧ sqN (k.s-g.s) x/4=1 := by
  refine ⟨two_load le_rfl _ (by norm_num),two_load zero_le_two _ (by norm_num),?_⟩
  norm_num [expanded,sq_sum,twoCell,corrected,R,grad,mem_J,alternating]

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.two_load
#print axioms Kasumi.PressureWork.sharp_storage
