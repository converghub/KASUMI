import PressureScanVerify

/-! Syntactic acceptance checks physical ranges and the time grid. A separate positive witness establishes consistency with at least one train. -/
namespace Kasumi.PressureScan
open Cut Finset
open Buried Buried.Hermite
open BuriedFV
open SlipShock (I)
variable (o : PressureScan.Data) (steps : List ℚ) (η : ℚ)

def grossQ := 4*o.t*(readQ o 1+3*o.n)

def middleProduct (k : ℕ) :=
  let W := checkAll (matrices o)
  let I := limitsQ o
  ((Cut.bisect W false k I).1+(Cut.bisect W true k I).2)/2

def tryPoint (k : ℕ) :=
  let c := newtonRow o o.n
  if candidate o c then c else middleProduct o k

structure Report where
  rounds : ℕ
  interval : Box ℚ
  shockRadius : ℚ
  coefficient : ℚ
  confirmed : Bool
  decomposition : QReport
  jointRadius : ℚ
  deriving Repr

def answer : Report :=
  let q := course o steps
  let K := roundsQ o η
  let E := certify o η
  let C := tryPoint o K
  let v := report q (qDepth q η) (mid E) (grossQ o)
  ⟨K,E,rad E,C,candidate o C,v,max (rad E) v.solverRadius⟩

def run : Option Report := if ready o steps η then some (answer o steps η) else none

structure Accepted (o : PressureScan.Data) (steps : List ℚ) (η : ℚ) (a : Range) : Prop where
  model : On o a
  length : 2 ≤ o.n
  sample : (o.s:ℝ) ∈ Set.Icc 0 (window a)
  error : 0 ≤ o.ε
  positive : 0 < η
  matchTime : (qSteps (course o steps)).sum = (o.t:ℝ)
  zero : o.raw 0=4*o.n
  integrator : Certified (course o steps) a η (mid (certify o η)) (grossQ o)
    (answer o steps η).decomposition

theorem succeed {r : Report} (hr : run o steps η = some r) :
    r=answer o steps η ∧ ∃ a, Accepted o steps η a := by
  rw [run] at hr
  split at hr
  · rename_i hv
    obtain ⟨h₁,hn,h₂,h₃,he,hη,ht,h₀⟩ := of_decide_eq_true hv
    let a := asRange (course o steps) h₁
    have ha : On o a := ⟨rfl,rfl⟩
    refine ⟨(Option.some.inj hr).symm, a, ha,hn,?_,he,hη,?_,h₀,report_verified h₁ hη⟩
    · rw [←window_exact o ha]
      exact ⟨by exact_mod_cast h₂,by exact_mod_cast h₃⟩
    rw [←qSteps_sum]
    exact congrArg Rat.cast ht
  contradiction

theorem ready_success (hr : ready o steps η = true) : run o steps η = some (answer o steps η) := by
  rw [run,if_pos hr]

variable {a : Range} (h : Accepted o steps η a)
include h
theorem gross_cast :
    (grossQ o:ℝ)=caloric a o.n o.s (qSteps (course o steps)).sum (realRow o.raw) := by
  simp [caloric,grossQ,h.matchTime,read_exact o h.model]

theorem count_exact : realRow o.raw 0=4*(o.n:ℝ) := by simp [realRow,h.zero]

theorem witness (hc : (answer o steps η).confirmed=true) (D : ℝ) (b : ℝ → ℝ) (y α : ℝ) :
    ∃ A : Train a, FitsScan D b y α A o.n o.s o.ε (realRow o.raw) ∧
      ((answer o steps η).coefficient : ℝ)=product A :=
  witness_valid o h.model _ (Nat.lt_of_lt_of_le (by decide : 0<2) h.length)
    (by exact_mod_cast h.sample.1) h.zero hc D b y α

end Kasumi.PressureScan
#print axioms Kasumi.PressureScan.succeed
#print axioms Kasumi.PressureScan.ready_success
#print axioms Kasumi.PressureScan.gross_cast
#print axioms Kasumi.PressureScan.count_exact
#print axioms Kasumi.PressureScan.witness
