import ConditionOutside

/-! Both isolated products are physically attained. Even convexity of the admissible product set fails if the bound on the observation origin is dropped. -/
namespace Kasumi.Condition
open Buried Buried.Hermite PressureScan

variable {P : List Device} {l u x y z d : ℝ}

variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

variable {A : Train pairRange}

def tripleLeft : Train pairRange := ⟨[3,6,6], by norm_num [Admits,pairRange]⟩
def tripleRight : Train pairRange := ⟨[4,4,7], by norm_num [Admits,pairRange]⟩

theorem triple_left : MeasuredPrefix D g y₀ α tripleData [sixth] tripleLeft ∧
    Buried.product tripleLeft=486 := by
  have hl : tripleLeft.points=[3,6,6] := rfl
  rw [triple_observed D g y₀ α hl]
  norm_num [Buried.product,hl,coeffs]

theorem triple_right : MeasuredPrefix D g y₀ α tripleData [sixth] tripleRight ∧
    Buried.product tripleRight=490 := by
  have hr : tripleRight.points=[4,4,7] := rfl
  rw [triple_observed D g y₀ α hr]
  norm_num [Buried.product,hr,coeffs]

theorem split_fiber (x : ℝ) :
    LegalProduct (plain tripleData) [sixth] x ↔ x=486 ∨ x=490 := by
  rw [legal_iff 0 (fun _ => 0) 0 0 (plain_basis triple_basis)]
  constructor
  · rintro ⟨A,hA,rfl⟩
    have hh := (unrestricted _ _ _ _ triple_basis).mp hA
    obtain ⟨u,v,w,he⟩ := List.length_eq_three.mp hh.1
    obtain ⟨h₁,h₂,h₃⟩ := (triple_observed _ _ _ _ he).mp hh
    have hs : Buried.product A=(u+3)*(v+3)*(w+3) := by
      simp [Buried.product,he,coeffs]
      ring
    rw [hs]
    exact sixth_forces h₁ h₂ h₃
  rintro (rfl|rfl)
  · obtain ⟨h₁,h₂⟩ := triple_left 0 (fun _ => 0) 0 0
    exact ⟨tripleLeft,(unrestricted _ _ _ _ triple_basis).mpr h₁,h₂.symm⟩
  obtain ⟨h₁,h₂⟩ := triple_right 0 (fun _ => 0) 0 0
  exact ⟨tripleRight,(unrestricted _ _ _ _ triple_basis).mpr h₁,h₂.symm⟩

theorem not_directed :
    ¬RightWay (matrices (plain tripleData)) (tests (plain tripleData) [sixth]) := by
  intro hw
  have hl := (split_fiber 486).mpr (Or.inl rfl)
  have hu := (split_fiber 490).mpr (Or.inr rfl)
  have hh : (488:ℝ)∈Set.Icc (486:ℝ) 490 := by norm_num
  have hm : LegalProduct (plain tripleData) [sixth] 488 :=
    ⟨⟨hl.1.1.trans hh.1,hh.2.trans hu.1.2⟩,convexity hw hl.2 hu.2 hh⟩
  have hv := (split_fiber _).mp hm
  norm_num at hv

end Kasumi.Condition
#print axioms Kasumi.Condition.triple_left
#print axioms Kasumi.Condition.triple_right
#print axioms Kasumi.Condition.split_fiber
#print axioms Kasumi.Condition.not_directed
