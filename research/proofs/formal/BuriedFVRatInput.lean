import BuriedFVRatKernel

/-! Input validation for the executable path. Domain and schedule acceptance transfer to the real model. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable {a : Range} {p t z d : ℝ}
variable (D B α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
open Method
variable {H : List ℝ} {h : ℝ} {m : Method}

structure QInput where
  lo : ℚ
  hi : ℚ
  steps : List ℚ
  count : ℕ
  deriving Repr

variable (q : QInput)

def qWindow := 1/(32*(1+(q.lo+3)/(2*(q.lo-1))))
def qDensity := (3*(1+q.hi)+1)/2
def qAvailable := 4*qDensity q*(1/(3*(1+q.hi)+1))^2
def qClock (h : ℚ) := (128/17)*h/qDensity q
def qDepth (η : ℚ) := Nat.log 14 ⌈qAvailable q/(η/(q.count+1:ℚ))⌉₊
def qSteps := q.steps.map (fun t : ℚ => (t:ℝ))

def validInput : Bool :=
  decide (1 < q.lo ∧ q.lo ≤ q.hi ∧ 0 < q.count ∧ (∀ h ∈ q.steps, 0 ≤ h) ∧
    q.steps.sum ≤ qWindow q)

def asRange (hv : validInput q = true) : Range where
  lo := q.lo
  hi := q.hi
  strong := by
    have he := of_decide_eq_true hv
    exact_mod_cast he.1
  valid := by
    have he := of_decide_eq_true hv
    exact_mod_cast he.2.1

variable (hv : validInput q = true)

theorem qWindow_cast : (qWindow q:ℝ)=window (asRange q hv) := by
  simp [qWindow,window,speed,asRange]

theorem qDensity_cast : (qDensity q:ℝ)=density (asRange q hv) := by
  simp [qDensity,density,load,Buried.guard,asRange]
  ring

theorem qClock_cast (h : ℚ) : (qClock q h:ℝ)=scale (asRange q hv) h := by
  simp [qClock,qDensity_cast q hv,scale,kappa]

theorem qAvailable_cast : (qAvailable q:ℝ)=available (asRange q hv) := by
  have hl : load (asRange q hv) = 3*(1+(q.hi:ℝ)) := by simp [load,Buried.guard,asRange]; ring
  simp [qAvailable,available,qDensity_cast q hv,seed,hl]

theorem qSteps_sum : (q.steps.sum:ℝ)=(qSteps q).sum := Rat.cast_list_sum (α:=ℝ) q.steps

theorem qSchedule : Schedule (asRange q hv) (qSteps q) := by
  have he := (of_decide_eq_true hv).2.2.2
  refine ⟨?_,?_⟩
  · rw [qSteps,List.forall_mem_map]
    intro h hh
    exact_mod_cast he.1 h hh
  rw [←qSteps_sum,←qWindow_cast]
  exact_mod_cast he.2

include hv in
theorem qCount : 0 < q.count := (of_decide_eq_true hv).2.2.1

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.qWindow_cast
#print axioms Kasumi.BuriedFV.qDensity_cast
#print axioms Kasumi.BuriedFV.qClock_cast
#print axioms Kasumi.BuriedFV.qAvailable_cast
#print axioms Kasumi.BuriedFV.qSteps_sum
#print axioms Kasumi.BuriedFV.qSchedule
#print axioms Kasumi.BuriedFV.qCount
