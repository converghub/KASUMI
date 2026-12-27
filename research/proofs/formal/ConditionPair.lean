import ConditionSynthesize

/-! An exact two-tile experiment, with the same raw pressure input as the executable examples. The remaining freedom is d² where the pressures are 5 − d and 5 + d. -/
namespace Kasumi.Condition
open Buried Buried.Hermite PressureScan

variable {P : List Device} {l u x y z d : ℝ}

def pairRange : Range := ⟨2,8,by norm_num,by norm_num⟩
def pairData : Data := ⟨2,2,8,0,1/112,0,fun i => if i=0 then 8 else if i=1 then 58/7 else 0⟩
def pairMeasure (d : ℝ) (f : Device) :=
  |(5-d-f.origin)^f.degree+(5+d-f.origin)^f.degree-f.center|≤(f.error:ℝ)

theorem pair_basis : Basis pairData pairRange := by
  constructor <;> norm_num [On,pairData,pairRange,realRow]

theorem pair_window : window pairRange = 1/112 := by
  norm_num [pairRange,window,speed]

theorem pair_agrees (A : Train pairRange) (h : A.points.length=2) :
    Agrees 0 (fun _ => 0) 0 0 A pairData.s pairData.n (realRow pairData.raw) ↔
    powers A.points 1=10 := by
  rw [scan_iff _ _ _ _ pair_basis.sample]
  have h₀ : decode pairRange pairData.s (realRow pairData.raw) 0=2 := by
    norm_num [decode,realRow,pairData]
  have h₁ : decode pairRange pairData.s (realRow pairData.raw) 1=10 := by
    norm_num [decode,realRow,pairData,lag,pair_window]
  constructor
  · exact fun hw => (hw 1 (by decide)).symm.trans h₁
  intro he j hj
  change j<2 at hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hl|rfl
  · obtain rfl : j=0 := by omega
    rw [h₀,zero_power,h];norm_num
  exact h₁.trans he.symm

theorem pair_list (A : Train pairRange) (h : A.points.length=2) (he : powers A.points 1=10) :
    ∃ d∈Set.Icc (-3:ℝ) 3, A.points=[5-d,5+d] := by
  obtain ⟨x,y,ht⟩ := List.length_eq_two.mp h
  rw [ht] at he
  simp [powers,testSum] at he
  have hp := A.valid x (by rw [ht];simp)
  change (2:ℝ)≤x ∧ x≤8 at hp
  refine ⟨5-x,⟨by linarith,by linarith⟩,?_⟩
  rw [ht]
  congr 1
  · ring
  simp only [List.cons.injEq,and_true]
  linarith

theorem pair_valid (hd : d∈Set.Icc (-3:ℝ) 3) :
    ∀ p∈[5-d,5+d], Admits pairRange p := by
  intro p hp
  change (2:ℝ)≤p ∧ p≤8
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl <;> constructor <;> linarith only [hd.1,hd.2]

theorem pair_product (A : Train pairRange) (he : A.points=[5-d,5+d]) :
    Buried.product A=64-d^2 := by
  simp [Buried.product,he,coeffs]
  ring

theorem pair_match (A : Train pairRange) (he : A.points=[5-d,5+d]) (f : Device) :
    Match A f ↔ pairMeasure d f := by
  simp [Match,pairMeasure,testSum,he]

end Kasumi.Condition
#print axioms Kasumi.Condition.pair_basis
#print axioms Kasumi.Condition.pair_window
#print axioms Kasumi.Condition.pair_agrees
#print axioms Kasumi.Condition.pair_list
#print axioms Kasumi.Condition.pair_valid
#print axioms Kasumi.Condition.pair_product
#print axioms Kasumi.Condition.pair_match
