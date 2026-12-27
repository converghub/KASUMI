import PressureExactTable

/-! Exact rational CG preserves each real state, including the freeze test and total field division. It performs one operator application per active iteration. -/
namespace Kasumi.PressureExact
open Finset PressureWork

variable {I : Type*} [Fintype I] (c : Cache I)
  (a : QVec I → QVec I) (A : Vec I →ₗ[ℝ] Vec I)

def iterateQ (s : ExactCG.State (Table I)) : ExactCG.State (Table I) :=
  let rr := innerQ s.r.get s.r.get
  if rr=0 then s else
    let ap := c.save (a s.p.get)
    let α := rr / innerQ s.p.get ap.get
    let r := c.save (s.r.get-α • ap.get)
    let β := innerQ r.get r.get / rr
    ⟨c.save (s.x.get+α • s.p.get),r,c.save (r.get+β • s.p.get)⟩

def statesQ (b : QVec I) : ℕ → ExactCG.State (Table I)
  | 0 => let r := c.save b
         ⟨c.save 0,r,r⟩
  | n+1 => iterateQ c a (statesQ b n)

def solveQ (b : QVec I) := (statesQ c a b (Fintype.card I)).x.get

noncomputable def stateReal (s : ExactCG.State (Table I)) : ExactCG.State (Vec I) :=
  ⟨embed s.x.get,embed s.r.get,embed s.p.get⟩

def Represents (a : QVec I → QVec I) (A : Vec I →ₗ[ℝ] Vec I) :=
  ∀ x, embed (a x)=A (embed x)

variable (ha : Represents a A)

include ha

theorem iterate_real (s : ExactCG.State (Table I)) :
    stateReal (iterateQ c a s) = ExactCG.step (dot I) A (stateReal s) := by
  classical
  by_cases he : innerQ s.r.get s.r.get=0
  · have he' := (inner_zero _).mp he
    simp only [iterateQ,ExactCG.step,stateReal,he,he',if_true]
  have he' := mt (inner_zero _).mpr he
  simp only [iterateQ,ExactCG.step,stateReal,he,he',if_false,c.law,embed_add,
    embed_sub,embed_smul,Rat.cast_div,inner_embed,ha _]
  rfl

theorem states_real (b : QVec I) (n : ℕ) :
    stateReal (statesQ c a b n) = ExactCG.run (dot I) A (embed b) 0 n := by
  induction n with
  | zero => simp [statesQ,stateReal,c.law,embed_zero,ExactCG.run]
  | succ n ih =>
    rw [statesQ,iterate_real _ _ A ha,ExactCG.run,ih]

theorem solve_real (b : QVec I) :
    embed (solveQ c a b)=ExactCG.solve (dot I) A (embed b) 0 (Fintype.card I) :=
  congrArg ExactCG.State.x (states_real c a A ha b _)

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.iterate_real
#print axioms Kasumi.PressureExact.states_real
#print axioms Kasumi.PressureExact.solve_real
