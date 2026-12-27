import PressureExactRows

/-! Rational endpoint adaptation implements the symmetric block solve on the doubled finite index set. Intermediate block actions are tabulated once. -/
namespace Kasumi.PressureExact
open PressureWork

variable {V E : Type*}

theorem pair_embed (x y : QVec V) :
    embed (Sum.elim x y)=Sum.elim (embed x) (embed y) := by
  funext i
  cases i <;> rfl

theorem first_embed (z : QVec (V ⊕ V)) : embed (fstVec z)=fstVec (embed z) := rfl
theorem second_embed (z : QVec (V ⊕ V)) : embed (sndVec z)=sndVec (embed z) := rfl

def normalQ [Fintype V] (c : Cache V) (T : QVec V → QVec V) (b : QVec V) :=
  solveQ c (fun x => T (c.save (T x)).get) (T b)

theorem normal_embed [Fintype V] (c : Cache V) {T : QVec V → QVec V}
    {L : Vec V →ₗ[ℝ] Vec V} (h : Represents T L) (b : QVec V) :
    embed (normalQ c T b)=normalSolve L (embed b) := by
  have hs : Represents (fun x => T (c.save (T x)).get) (L.comp L) := by
    intro x
    dsimp only
    rw [c.law,h _,h _]
    rfl
  rw [normalQ,solve_real _ _ _ hs,h _]
  rfl

variable [DecidableEq V] {a : Data V E} (c : Engine a)

def blockQ (s t : QVec V) (z : QVec (V ⊕ V)) : QVec (V ⊕ V) :=
  Sum.elim (action c t (fstVec z)+action c s (sndVec z)) (action c s (fstVec z))

def adjustedQ [Fintype V] (s t : QVec V) :=
  let r := c.cache.save (netQ c a.u)
  fstVec (normalQ (doubleCache c.cache) (blockQ c s t) (Sum.elim r.get r.get))

variable [Fintype E] {g k : Mesh V E} {s t : QVec V}
    (hs : Matches a s g) (ht : Matches a t k)

include hs ht

theorem block_embed : Represents (blockQ c s t) (blockSystem g k) := by
  intro z
  rw [blockQ,pair_embed,embed_add,action_embed c ht _,action_embed c hs _,
    action_embed c hs _,first_embed,second_embed]
  rfl

theorem adjusted_embed [Fintype V] : embed (adjustedQ c s t) = adjusted g k (embed a.u) := by
  have hh : embed (Sum.elim (netQ c a.u) (netQ c a.u))=blockTarget g k (embed a.u) := by
    rw [pair_embed,blockTarget,←net_embed c ht,←net_embed c hs]
  simp only [adjustedQ,c.cache.law,first_embed,normal_embed _ (block_embed c hs ht),hh,adjusted]

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.pair_embed
#print axioms Kasumi.PressureExact.first_embed
#print axioms Kasumi.PressureExact.second_embed
#print axioms Kasumi.PressureExact.normal_embed
#print axioms Kasumi.PressureExact.block_embed
#print axioms Kasumi.PressureExact.adjusted_embed
