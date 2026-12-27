import PacketCache

/-! Double the refinement depth until one scalar is accepted. This execution path never constructs a matrix. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {m : ℕ} (I : Input m) (r : ℚ)

def reachesRound (T : Table m) := ∃ j, (usingTable (I.n+2) I.B I.D I.time r I.prob
  T (16*2^j)).isSome=true

theorem ready (hi : I.ok=true) : reachesRound I r (prepare (I.n+2) I.prob) := by
  obtain ⟨hb,hd,hv,ht⟩ := data I hi
  obtain ⟨j,hj⟩ := eventually (n:=I.n) hb hd hv ht r
  exact ⟨j,by rw [using_eq (by omega : 0<I.n+2)];exact hj⟩

def untilFound (T : Table m) (he : reachesRound I r T) : ℕ × ℚ :=
  let k := 16*2^Nat.find he
  (k,(usingTable (I.n+2) I.B I.D I.time r I.prob T k).get (Nat.find_spec he))

def swift : Option (ℕ × ℚ) :=
  if hi : I.ok=true then some (untilFound I r (prepare (I.n+2) I.prob) (ready I r hi))
  else none

def auditFast (z : ℚ) : Option Ordering :=
  if I.ok then verifyWith (I.n+2) I.B I.D I.time r I.prob (prepare (I.n+2) I.prob) z else none

def enclose (k : ℕ) :=
  let X := find (accept (I.n+2) I.B I.prob (prepare (I.n+2) I.prob)) (shrink (I.n+2) I.B I.D) k
  (level (I.n+2) I.B I.time X.1,level (I.n+2) I.B I.time X.2)

theorem enclose_eq (k : ℕ) :
    enclose I k=band (I.n+2) I.B I.D I.time I.prob k := by
  rw [enclose,same_table (by omega : 0<I.n+2)];rfl

theorem audit_eq (z : ℚ) : auditFast I r z=audit I r z := by
  rw [auditFast,check_eq (by omega : 0<I.n+2)]
  rfl

theorem succeeds (hi : I.ok=true) :
    ∃ p, swift I r=some p ∧ auditFast I r p.2=some (heatOrder (I.n+1) I.B I.D I.time r I.prob) := by
  rw [swift,dif_pos hi]
  refine ⟨_,rfl,?_⟩
  let he := ready I r hi
  let T := prepare (I.n+2) I.prob
  let g := untilFound I r T he
  have ht : usingTable (I.n+2) I.B I.D I.time r I.prob T g.1=some g.2 :=
    Option.get_mem (Nat.find_spec he)
  have hv : (verifyWith (I.n+2) I.B I.D I.time r I.prob T g.2).isSome=true :=
    List.find?_some (p:=fun z => (verifyWith (I.n+2) I.B I.D I.time r I.prob T z).isSome) ht
  obtain ⟨o,ho⟩ := Option.isSome_iff_exists.mp hv
  have hs : auditFast I r g.2=some o := by rw [auditFast,if_pos hi];exact ho
  exact hs.trans (congrArg some (accepts I ((audit_eq I r _).symm.trans hs)))

end Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.ready
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.enclose_eq
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.audit_eq
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.succeeds
