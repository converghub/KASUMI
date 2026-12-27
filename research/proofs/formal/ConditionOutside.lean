import ConditionPairRange

/-! The calibrated-origin restriction has a concrete failure mode. The same exact three-term prefix and one interior-centered sixth moment permit precisely two separated products. -/
namespace Kasumi.Condition
open Buried Buried.Hermite PressureScan

variable {P : List Device} {l u x y z d : ℝ}

variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

variable {A : Train pairRange}

def tripleData : Data :=
  ⟨3,2,8,0,1/112,0,fun i => if i=0 then 12 else if i=1 then 87/7 else 411/28⟩
def sixth : Device := ⟨6,5,0,66,0⟩

theorem triple_basis : Basis tripleData pairRange := by
  constructor <;> norm_num [On,tripleData,pairRange,realRow]

theorem origin_invalid : ¬Okay pairRange [sixth] := by
  norm_num [Okay,pairRange,sixth]

theorem triple_observed (he : A.points=[x,y,z]) :
    MeasuredPrefix D g y₀ α tripleData [sixth] A ↔
      x+y+z=15 ∧ x^2+y^2+z^2=81 ∧ (x-5)^6+(y-5)^6+(z-5)^6=66 := by
  have h₀ : decode pairRange tripleData.s (realRow tripleData.raw) 0=3 := by
    norm_num [decode,realRow,tripleData]
  have h₁ : decode pairRange tripleData.s (realRow tripleData.raw) 1=15 := by
    norm_num [decode,realRow,tripleData,lag,pair_window]
  have h₂ : decode pairRange tripleData.s (realRow tripleData.raw) 2=81 := by
    norm_num [decode,realRow,tripleData,lag,pair_window]
  have hm : (∀ f∈[sixth], Match A f) ↔ (x-5)^6+(y-5)^6+(z-5)^6=66 := by
    norm_num [Match,sixth,he,testSum,add_assoc,sub_eq_zero]
  rw [MeasuredPrefix,scan_iff _ _ _ _ triple_basis.sample,hm]
  constructor
  · rintro ⟨_,hs,hf⟩
    have hx := (hs 1 (by decide)).symm.trans h₁
    have hy := (hs 2 (by decide)).symm.trans h₂
    simp only [powers,testSum,he,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,pow_one,←add_assoc] at hx hy
    exact ⟨hx,hy,hf⟩
  rintro ⟨hx,hy,hf⟩
  refine ⟨by rw [he];rfl,?_,hf⟩
  intro j hj
  change j<3 at hj
  have hh : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases hh with rfl|rfl|rfl
  · rw [h₀,zero_power,he];norm_num
  · rw [h₁,he]
    simpa [powers,testSum,←add_assoc] using hx.symm
  rw [h₂,he]
  simpa [powers,testSum,←add_assoc] using hy.symm

theorem cubic_identity (h : x+y+z=0) :
    x^6+y^6+z^6=(x^2+y^2+z^2)^3/4+3*(x*y*z)^2 := by
  rw [show z = -x-y by linarith only [h]]
  ring

theorem sixth_forces (h₁ : x+y+z=15) (h₂ : x^2+y^2+z^2=81)
    (h₃ : (x-5)^6+(y-5)^6+(z-5)^6=66) :
    (x+3)*(y+3)*(z+3)=486 ∨ (x+3)*(y+3)*(z+3)=490 := by
  have h₄ : (x-5)^2+(y-5)^2+(z-5)^2=6 := by linarith only [h₁,h₂]
  have h₅ := cubic_identity (x:=x-5) (y:=y-5) (z:=z-5) (by linarith only [h₁])
  rw [h₃,h₄] at h₅
  have h₆ : (x+3)*(y+3)*(z+3)=488+(x-5)*(y-5)*(z-5) := by
    nlinarith only [congrArg (fun w : ℝ => w^2) h₁,h₁,h₂]
  have hv : ((x-5)*(y-5)*(z-5)+2)*((x-5)*(y-5)*(z-5)-2)=0 := by
    linarith only [h₅]
  rcases mul_eq_zero.mp hv with h|h
  · left; linarith only [h₆,h]
  right; linarith only [h₆,h]

end Kasumi.Condition
#print axioms Kasumi.Condition.triple_basis
#print axioms Kasumi.Condition.origin_invalid
#print axioms Kasumi.Condition.triple_observed
#print axioms Kasumi.Condition.cubic_identity
#print axioms Kasumi.Condition.sixth_forces
