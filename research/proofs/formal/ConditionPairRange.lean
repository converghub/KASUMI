import ConditionPair

/-! The physical fiber of the two-tile experiment is an explicit one-dimensional interval, including its repeated-root cases. -/
namespace Kasumi.Condition
open Buried Buried.Hermite PressureScan

variable {P : List Device} {l u x y z d : ℝ}

theorem pair_legal (P : List Device) (x : ℝ) :
    LegalProduct (plain pairData) P x ↔
      ∃ d∈Set.Icc (-3:ℝ) 3, x=64-d^2 ∧ ∀ f∈P, pairMeasure d f := by
  rw [legal_iff 0 (fun _ => 0) 0 0 (plain_basis pair_basis)]
  constructor
  · rintro ⟨A,hA,rfl⟩
    obtain ⟨hn,hs,hf⟩ := (unrestricted _ _ _ _ pair_basis).mp hA
    obtain ⟨d,hd,he⟩ := pair_list A hn ((pair_agrees A hn).mp hs)
    exact ⟨d,hd,pair_product A he,fun f h => (pair_match _ he f).mp (hf f h)⟩
  rintro ⟨d,hd,rfl,hf⟩
  let A : Train pairRange := ⟨[5-d,5+d],pair_valid hd⟩
  have he : A.points=[5-d,5+d] := rfl
  have hn : A.points.length=2 := rfl
  have hm : powers A.points 1=10 := by simp [he,powers,testSum];ring
  exact ⟨A,(unrestricted _ _ _ _ pair_basis).mpr ⟨hn,(pair_agrees A hn).mpr hm,
    fun f h => (pair_match A he f).mpr (hf f h)⟩,(pair_product A he).symm⟩

theorem pair_limits (hl : 0≤l) (hlu : l≤u) (hu : u≤9)
    (hs : ∀ d∈Set.Icc (-3:ℝ) 3, (∀ f∈P, pairMeasure d f) ↔ d^2∈Set.Icc l u) :
    LimitsOf (plain pairData) P (64-u) (64-l) := by
  refine ⟨by linarith,fun x => ?_⟩
  change LegalProduct (plain pairData) P x ↔ _
  rw [pair_legal]
  constructor
  · rintro ⟨d,hd,rfl,hf⟩
    have hh := (hs d hd).mp hf
    exact ⟨by linarith only [hh.2],by linarith only [hh.1]⟩
  intro hx
  have h₀ : 0≤64-x := by linarith only [hx.2,hl]
  have h₁ : 64-x≤9 := by linarith only [hx.1,hu]
  have he := Real.sq_sqrt h₀
  have hd : Real.sqrt (64-x)∈Set.Icc (-3:ℝ) 3 :=
    ⟨by linarith only [Real.sqrt_nonneg (64-x)],by nlinarith⟩
  exact ⟨_,hd,by linarith only [he],(hs _ hd).mpr
    ⟨by linarith only [hx.2,he],by linarith only [hx.1,he]⟩⟩

theorem pair_value (x : ℝ) :
    valueAt (plain pairData) pairRange pairData.t x=(64/7)/x := by
  norm_num [valueAt,heat,intercept,numerator,computed,row,table,Buried.update,convolution,shiftPowers,
    translate,decode,realRow,plain,pairData,lag,pair_window]

theorem pair_risk (x y : ℝ) :
    risk (plain pairData) pairRange pairData.t x y=((64/7)/x-(64/7)/y)/2 := by
  rw [risk,pair_value,pair_value]

end Kasumi.Condition
#print axioms Kasumi.Condition.pair_legal
#print axioms Kasumi.Condition.pair_limits
#print axioms Kasumi.Condition.pair_value
#print axioms Kasumi.Condition.pair_risk
