import ConditionGeneralAccuracy

/-! The outer option checks the input domain. The inner option distinguishes impossible measurements from an actual guaranteed result. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan
open BuriedFV

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : PressureScan.Data} {P : List Device} {S : List Band} {f : Device}
variable {grid : List ℚ} {η : ℚ}
variable {l u : ℝ} {r : Summary} {R : ℚ}

def fullBundle (o : PressureScan.Data) (S : List Band) (grid : List ℚ) (η : ℚ) (k : ℕ)
    (M : System o.n) (I : Cut.Box ℚ) : Summary :=
  let U := reach M S I false k
  let J := (U.1,(reach M S I true k).2)
  let E := (heatQ o J.2,heatQ o J.1)
  let q := course o grid
  let sol := report q (qDepth q η) (Cut.mid E) (grossQ o)
  ⟨⟨true,k,U⟩,k,J,E,rad E,sol,max (rad E) sol.solverRadius⟩

def broadResult (o : PressureScan.Data) (S : List Band) (grid : List ℚ) (η : ℚ) :=
  fullBundle o S grid η (roundsQ o η) (matrices o) (limitsQ o)

def broadSolve (o : PressureScan.Data) (S : List Band) (grid : List ℚ) (η : ℚ) :
    Option (Option Summary) :=
  if ready o grid η then
    if anyPoint (matrices o) S (limitsQ o) then some (some (broadResult o S grid η))
    else some none
  else none

structure BroadReady (o : PressureScan.Data) (S : List Band) (grid : List ℚ)
    (η : ℚ) (a : Range) : Prop where
  base : Basis o a
  feasible : Possible (matrices o) S (limitsQ o)
  positive : 0<η
  time : (qSteps (course o grid)).sum=(o.t:ℝ)
  integrator : Certified (course o grid) a η (Cut.mid (signal o S (roundsQ o η))) (grossQ o)
    (broadResult o S grid η).solution

theorem broad_ready (hw : ready o grid η=true) (hp : Possible (matrices o) S (limitsQ o)) :
    ∃ a, BroadReady o S grid η a := by
  obtain ⟨h₁,hn,h₂,_,_,he,ht,h₀⟩ := of_decide_eq_true hw
  let a := asRange (course o grid) h₁
  have ha : On o a := ⟨rfl,rfl⟩
  refine ⟨a,⟨ha,hn,by exact_mod_cast h₂,by simp [realRow,h₀]⟩,hp,he,?_,report_verified h₁ he⟩
  rw [←qSteps_sum]
  exact congrArg Rat.cast ht

theorem broad_built (hr : broadSolve o S grid η=some (some r)) :
    r=broadResult o S grid η ∧ ∃ a, BroadReady o S grid η a := by
  rw [broadSolve] at hr
  split at hr
  · split at hr
    · exact ⟨(Option.some.inj (Option.some.inj hr)).symm,broad_ready ‹_› ((any_point ..).mp ‹_›)⟩
    cases hr
  cases hr

theorem broad_absent (hr : broadSolve o S grid η=some none)
    (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ) :
    ∃ a, Basis o a ∧ ¬ ∃ A : Train a, Conforms D g y₀ α o S A := by
  rw [broadSolve] at hr
  split at hr
  · rename_i hw
    split at hr
    · cases hr
    rename_i hn
    have hp : prepare o [] grid η=true := by simp [prepare,hw]
    obtain ⟨a,h⟩ := enabled hp
    exact ⟨a,h.base, fun ha => hn ((any_point ..).mpr ((broad_iff D g y₀ α h.base S).mpr ha))⟩
  cases hr

end Kasumi.Condition
#print axioms Kasumi.Condition.broad_ready
#print axioms Kasumi.Condition.broad_built
#print axioms Kasumi.Condition.broad_absent
