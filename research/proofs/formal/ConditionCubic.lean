import ConditionSplitRisk

/-! The physical three-tile family realizes every deviation in [−2,2] with the exact same lower-order pressure history. -/
namespace Kasumi.Condition
open Buried Buried.Hermite PressureScan

variable {P : List Device} {l u x y z d : ℝ}

variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

variable {A : Train pairRange}

variable {c : ℝ} {r δ q : ℚ}

def Fixed (A : Train pairRange) :=
  A.points.length=3 ∧ Agrees D g y₀ α A tripleData.s 3 (realRow tripleData.raw)

noncomputable def deviation (A : Train pairRange) := Buried.product A-488

theorem fixed_legal (x : ℝ) :
    LegalProduct (plain tripleData) [] x ↔
      ∃ A : Train pairRange, Fixed D g y₀ α A ∧ x=Buried.product A := by
  rw [legal_iff D g y₀ α (plain_basis triple_basis)]
  have hm (A : Train pairRange) : Measured D g y₀ α (plain tripleData) [] A ↔ Fixed D g y₀ α A := by
    rw [unrestricted D g y₀ α triple_basis]
    simp [MeasuredPrefix,Fixed,tripleData]
  simp only [hm]

theorem realize_deviation (hc : c∈Set.Icc (-2:ℝ) 2) :
    ∃ A : Train pairRange, Fixed D g y₀ α A ∧ deviation A=c := by
  obtain ⟨h₁,h₂⟩ := triple_left D g y₀ α
  obtain ⟨h₃,h₄⟩ := triple_right D g y₀ α
  have hl := (fixed_legal D g y₀ α 486).mpr ⟨tripleLeft,⟨h₁.1,h₁.2.1⟩,h₂.symm⟩
  have hu := (fixed_legal D g y₀ α 490).mpr ⟨tripleRight,⟨h₃.1,h₃.2.1⟩,h₄.symm⟩
  have hh : 488+c∈Set.Icc (486:ℝ) 490 := by constructor <;> linarith only [hc.1,hc.2]
  have ho : RightWay (matrices (plain tripleData)) (tests (plain tripleData) []) :=
    oriented (plain_basis triple_basis) (by simp [Okay])
  have hm : LegalProduct (plain tripleData) [] (488+c) :=
    ⟨⟨hl.1.1.trans hh.1,hh.2.trans hu.1.2⟩,convexity ho hl.2 hu.2 hh⟩
  obtain ⟨A,hA,hp⟩ := (fixed_legal D g y₀ α _).mp hm
  exact ⟨A,hA,by rw [deviation,←hp];ring⟩

theorem fixed_powers (h : Fixed D g y₀ α A) (he : A.points=[x,y,z]) :
    x+y+z=15 ∧ x^2+y^2+z^2=81 := by
  have hs := (scan_iff D g y₀ α triple_basis.sample).mp h.2
  have h₁ : decode pairRange tripleData.s (realRow tripleData.raw) 1=15 := by
    norm_num [decode,realRow,tripleData,lag,pair_window]
  have h₂ : decode pairRange tripleData.s (realRow tripleData.raw) 2=81 := by
    norm_num [decode,realRow,tripleData,lag,pair_window]
  have hx := (hs 1 (by decide)).symm.trans h₁
  have hy := (hs 2 (by decide)).symm.trans h₂
  simp only [powers,testSum,he,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,pow_one,←add_assoc] at hx hy
  exact ⟨hx,hy⟩

theorem centered_cubic (h : Fixed D g y₀ α A) :
    ∃ x y z : ℝ, A.points=[5+x,5+y,5+z] ∧ x+y+z=0 ∧ x^2+y^2+z^2=6 ∧ deviation A=x*y*z := by
  obtain ⟨p,q,r,he⟩ := List.length_eq_three.mp h.1
  obtain ⟨h₁,h₂⟩ := fixed_powers D g y₀ α h he
  refine ⟨p-5,q-5,r-5,by simp [he],by linarith only [h₁],by linarith only [h₁,h₂],?_⟩
  simp only [deviation,Buried.product,he,List.length_cons,List.length_nil,coeffs]
  nlinarith only [congrArg (fun w : ℝ => w^2) h₁,h₁,h₂]

end Kasumi.Condition
#print axioms Kasumi.Condition.fixed_legal
#print axioms Kasumi.Condition.realize_deviation
#print axioms Kasumi.Condition.fixed_powers
#print axioms Kasumi.Condition.centered_cubic
