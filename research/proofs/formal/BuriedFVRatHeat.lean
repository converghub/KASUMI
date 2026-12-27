import BuriedFVRatSweep

/-! Exact rational implementation of the heat bracket, both discrete solutions and signed reconstruction. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord


open Method
structure QHeat where
  lower : ℚ
  upper : ℚ
  implicitHeat : ℚ
  predictorHeat : ℚ
  deriving Repr

def qHeat (q : QInput) (n : ℕ) : QHeat :=
  let g := evaluate q n
  let A := qAvailable q
  ⟨A*(1-g.hi),A*(1-g.lo),A*(1-g.be^2),A*(1-g.fe^2)⟩

structure Matches (a : Range) (H : List ℝ) (n : ℕ) (q : QHeat) : Prop where
  lower : (q.lower:ℝ)=lowExact n a H
  upper : (q.upper:ℝ)=highExact n a H
  implicitHeat : (q.implicitHeat:ℝ)=changeU a implicitStep H
  predictorHeat : (q.predictorHeat:ℝ)=changeU a predictor H

structure QTerms where
  compression : ℚ
  shock : ℚ
  friction : ℚ
  space : ℚ
  time : ℚ
  iterate : ℚ
  deriving Repr

def asTerms (q : QTerms) : Components :=
  ⟨q.compression,q.shock,q.friction,q.space,q.time,q.iterate⟩

def qTerms (q : QInput) (z : QHeat) (S G : ℚ) : QTerms :=
  let E := (z.lower+z.upper)/2
  let D := q.count*(16*q.steps.sum)
  ⟨G-S-D,S,D,q.count*E-G,q.count*(z.implicitHeat-E),q.count*(z.predictorHeat-z.implicitHeat)⟩

def qUncertainty (q : QInput) (z : QHeat) := q.count*((z.upper-z.lower)/2)

variable (q : QInput) (hv : validInput q = true) (n : ℕ)
theorem qHeat_cast : Matches (asRange q hv) (qSteps q) n (qHeat q n) := by
  obtain ⟨h1,h2,h3,h4⟩ := evaluate_cast q hv n
  constructor <;> simp [qHeat,qAvailable_cast q hv,h1,h2,h3,h4,lowExact,highExact,heat_scale]

theorem qTerms_cast (S G : ℚ) :
    asTerms (qTerms q (qHeat q n) S G) = direct n (asRange q hv) q.count (qSteps q) S G := by
  obtain ⟨hl,hu,hb,hf⟩ := qHeat_cast q hv n
  simp only [asTerms,qTerms,direct,assemble,center,iterError]
  push_cast
  rw [hl,hu,hb,hf]
  rfl

theorem qUncertainty_cast :
    (qUncertainty q (qHeat q n):ℝ) = q.count*spreadE n (asRange q hv) (qSteps q) := by
  obtain ⟨hl,hu,_,_⟩ := qHeat_cast q hv n
  simp [qUncertainty,hl,hu,spreadE]

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.qHeat_cast
#print axioms Kasumi.BuriedFV.qTerms_cast
#print axioms Kasumi.BuriedFV.qUncertainty_cast
