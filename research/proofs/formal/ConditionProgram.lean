import ConditionAccuracy
import ConditionWitness
import ConditionHistory

/-! Rational solver and domain checks. Shared polynomial traces and the three pencil matrices are computed before the two searches and the consistency test. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan
open BuriedFV

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : PressureScan.Data} {P : List Device} {f : Device}
variable {grid : List ℚ} {η : ℚ}

structure Summary where
  finding : Finding
  count : ℕ
  products : Cut.Box ℚ
  shock : Cut.Box ℚ
  heatRadius : ℚ
  solution : QReport
  joint : ℚ
  deriving Repr

def prepare (o : PressureScan.Data) (P : List Device) (grid : List ℚ) (η : ℚ) : Bool :=
  decide (ready o grid η=true ∧ ∀ f∈P, f.origin≤o.lo ∧ 0≤f.time ∧ f.time≤T o ∧ 0≤f.error)

def bundle (o : PressureScan.Data) (grid : List ℚ) (η : ℚ) (k : ℕ)
    (M : System o.n) (S : List Band) (I : Cut.Box ℚ) : Summary :=
  let W := route M S
  let J := ((Cut.bisect W false k I).1,(Cut.bisect W true k I).2)
  let F := locateAll M S I k (guesses o (Cut.mid J))
  let E := (heatQ o J.2,heatQ o J.1)
  let q := course o grid
  let sol := report q (qDepth q η) (Cut.mid E) (grossQ o)
  ⟨F,k,J,E,rad E,sol,max (rad E) sol.solverRadius⟩

def make (o : PressureScan.Data) (P : List Device) (grid : List ℚ) (η : ℚ) :=
  bundle o grid η (roundsQ o η) (matrices o) (tests o P) (limitsQ o)

def compute (o : PressureScan.Data) (P : List Device) (grid : List ℚ) (η : ℚ) :=
  if prepare o P grid η then some (make o P grid η) else none

structure Enabled (o : PressureScan.Data) (P : List Device) (grid : List ℚ)
    (η : ℚ) (a : Range) : Prop where
  base : Basis o a
  sensors : Okay a P
  positive : 0<η
  time : (qSteps (course o grid)).sum=(o.t:ℝ)
  integrator : Certified (course o grid) a η (Cut.mid (output o P (roundsQ o η))) (grossQ o)
    (make o P grid η).solution

theorem enabled (h : prepare o P grid η=true) : ∃ a, Enabled o P grid η a := by
  obtain ⟨hr,hp⟩ := of_decide_eq_true h
  obtain ⟨h₁,hn,h₂,_,_,he,ht,h₀⟩ := of_decide_eq_true hr
  let a := asRange (course o grid) h₁
  have ha : On o a := ⟨rfl,rfl⟩
  refine ⟨a,⟨ha,hn,by exact_mod_cast h₂,by simp [realRow,h₀]⟩,?_,he,?_,report_verified h₁ he⟩
  · intro f hf
    obtain ⟨hb,hc,hd,hv⟩ := hp f hf
    rw [←ha.1,←window_exact o ha]
    exact ⟨by exact_mod_cast hb,⟨by exact_mod_cast hc,by exact_mod_cast hd⟩,hv⟩
  rw [←qSteps_sum]
  exact congrArg Rat.cast ht

theorem built {r : Summary} (h : compute o P grid η=some r) :
    r=make o P grid η ∧ ∃ a, Enabled o P grid η a := by
  rw [compute] at h
  split at h
  · exact ⟨(Option.some.inj h).symm,enabled ‹_›⟩
  contradiction

end Kasumi.Condition
#print axioms Kasumi.Condition.enabled
#print axioms Kasumi.Condition.built
