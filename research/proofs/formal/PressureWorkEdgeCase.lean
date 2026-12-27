import PressureWorkMoment

/-! With one newly active cell, the zero-mean pressure gives the wrong one-sided direction for a strictly decreasing work error. The adapted pressure has the opposite sign. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical

def oneActive : Mesh Bool Unit where
  src := fun _ => false
  dst := fun _ => true
  w := fun _ => 1
  s := fun i => if i then 1 else 0
  pos _ := one_pos
  nn i := by split_ifs <;> norm_num

def shiftedTwo : Vec Bool := fun i => if i then 0 else -2

theorem gauge_counterexample :
    let g := twoCell 0 le_rfl
    let u : Vec Unit := fun _ => 2
    let p := alternating (1/2)
    let z := alternating 1
    let F := workAt g oneActive u p 0
    Solves g u z ∧ Solves g u shiftedTwo ∧
      rate g oneActive p z=3/8 ∧ rate g oneActive p shiftedTwo= -1/8 ∧
      ∀ t ∈ Domain, 0 < t → F t < F 0 := by
  let g := twoCell 0 le_rfl
  let u : Vec Unit := fun _ => 2
  let p := alternating (1/2)
  have hs : SameLayout g oneActive := ⟨rfl,rfl⟩
  have hz : Solves g u shiftedTwo := by
    rw [Solves,applyA]
    funext i
    cases i <;> norm_num [Pi.add_apply,net,mem_S,mem_J,degreeWeight,grad,twoCell,
      shiftedTwo,g,u]
  have hr : rate g oneActive p shiftedTwo= -1/8 := by
    norm_num [rate,sq_sum,g,twoCell,oneActive,p,shiftedTwo,alternating]
  refine ⟨two_load le_rfl _ (by norm_num),hz,?_,hr,?_⟩
  · norm_num [rate,sq_sum,oneActive,twoCell,alternating]
  intro t ht hp
  have h₀ : (0:ℝ) ∈ Domain := ⟨le_rfl,zero_le_one⟩
  have hq : Solves (interpolate g oneActive h₀) u shiftedTwo := by rw [first_graph]; exact hz
  have he := rate_upper g oneActive hs rfl p 0 h₀ hq t ht
  rw [hr] at he
  exact he.trans_lt (add_lt_of_neg_right _
    (mul_neg_of_pos_of_neg (sub_pos.mpr hp) (by norm_num)))

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.gauge_counterexample
