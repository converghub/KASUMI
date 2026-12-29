import ImpactBlockingFive
import ImpactBlockingRange

/-! The five-site experiment has an explicit conditional profile on
a pressure segment with fixed temperature. A global tangent bound holds
for all physical prices. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Five
open Quadratic Set Receipt

open Removal Robust

variable {x y u h B : ℝ} {N : Set Quote} {g : Quote → ℝ}

def atPrice (x y : ℝ) : Quote := (10+x,10+y)

def lowerAt (x : ℝ) := -1 + 2*x + x^2/2
def upperAt (x : ℝ) := 1 + x/2 - x^2/2

theorem target_eq : target A l r = pair 10 0 := by
  norm_num [target,A,table,data,common,l,r,left,right,reading,value,List.get]

theorem right_eq : (A r).U = 300 := by
  norm_num [A,table,data,common,r,right,reading,List.get,value]

theorem unit_data : FitsTable 1 A := by
  simpa only [A,show value 2 2 = 1 by norm_num [value]] using (CappedCheck.sound audited).2

theorem unit_hidden : pair 10 0 ∉ range (site ∘ A) := by
  have he := CappedCheck.away (D := 2) (by decide) hidden
  change target A l r ∉ range (site ∘ A) at he
  rwa [target_eq] at he

theorem active (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    Minima 1 10 0 A (atPrice x 0) (⟨2,by decide⟩ : Fin 7) (⟨5,by decide⟩ : Fin 7) := by
  constructor <;> intro i <;> change Fin 7 at i <;> fin_cases i <;>
    norm_num [low,high,eval,Quadratic.lower,Quadratic.upper,A,table,data,common,left,right,
      reading,value,List.get,atPrice,normSq,supportPlane] <;> linarith

theorem active_low : -low 1 10 0 A (atPrice x 0) (⟨2,by decide⟩ : Fin 7) = lowerAt x := by
  norm_num [low,eval,Quadratic.lower,A,table,data,common,reading,value,List.get,atPrice,normSq,
    supportPlane,lowerAt]
  ring

theorem active_high : high 1 10 0 A (atPrice x 0) (⟨5,by decide⟩ : Fin 7) = upperAt x := by
  norm_num [high,eval,Quadratic.upper,A,table,data,common,reading,value,List.get,atPrice,normSq,
    upperAt]
  ring

theorem profile (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    (∀ i, 0 < eval (sensor 1 10 0 0 0 A i) u (atPrice x 0)) ↔
      u ∈ Ioo (lowerAt x) (upperAt x) := by
  rw [open_sensor (active hx hx'),active_low,active_high]
  simp only [atPrice,add_zero]
  exact ⟨fun h => h.2.2,fun h => ⟨by linarith,by norm_num,h⟩⟩

theorem interval (hx : 0 ≤ x) (hx' : x ≤ 1/2) : lowerAt x < upperAt x := by
  unfold lowerAt upperAt
  nlinarith

theorem supporting (he : ∀ i, 0 < eval (sensor 1 10 0 0 0 A i) u (atPrice x y))
    (hh : 0 ≤ h) (hh' : h ≤ 1/4) :
    -1 + (1/2-2*h)*x < u ∧ u < 1 + 2*h^2 + (1/2-2*h)*x := by
  have h1 := he (.inl ((⟨2,by decide⟩ : Fin 7),false))
  have h2 := he (.inl ((⟨3,by decide⟩ : Fin 7),false))
  have h3 := he (.inl ((⟨4,by decide⟩ : Fin 7),false))
  have h4 := he (.inl ((⟨5,by decide⟩ : Fin 7),true))
  have h5 := he (.inl ((⟨6,by decide⟩ : Fin 7),true))
  norm_num [sensor,eval,Quadratic.lower,Quadratic.upper,A,table,data,common,reading,value,
    List.get,atPrice,normSq,supportPlane] at h1 h2 h3 h4 h5
  constructor
  · rcases le_total 0 x with hx|hx
    · nlinarith only [h1,hx,sq_nonneg x,sq_nonneg y,mul_nonneg hh hx]
    nlinarith only [h2,h3,sq_nonneg x,sq_nonneg y,hx,
      mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1/4-h by linarith) hx]
  nlinarith only [h4,h5,sq_nonneg y,sq_nonneg (x-2*h)]

end Kasumi.Impact.Envelope.Blocking.Five
#print axioms Kasumi.Impact.Envelope.Blocking.Five.target_eq
#print axioms Kasumi.Impact.Envelope.Blocking.Five.right_eq
#print axioms Kasumi.Impact.Envelope.Blocking.Five.unit_data
#print axioms Kasumi.Impact.Envelope.Blocking.Five.unit_hidden
#print axioms Kasumi.Impact.Envelope.Blocking.Five.active
#print axioms Kasumi.Impact.Envelope.Blocking.Five.active_low
#print axioms Kasumi.Impact.Envelope.Blocking.Five.active_high
#print axioms Kasumi.Impact.Envelope.Blocking.Five.profile
#print axioms Kasumi.Impact.Envelope.Blocking.Five.interval
#print axioms Kasumi.Impact.Envelope.Blocking.Five.supporting
