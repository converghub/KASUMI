import CaseForceBoundary
import CaseForceCheck

/-! Each internal free edge has the same three nodes on both sides.
The P2 inlet/wall/body constraints do not enter the free graph. -/
namespace Kasumi.CaseForce.Patch.Snapshot

def faceData (ij : Fin 40 × Fin 3) : Node × Node × Node :=
  let t := tri ij.1
  if ij.2=0 then (t.b,t.bc,t.c)
  else if ij.2=1 then (t.c,t.ac,t.a) else (t.a,t.ab,t.b)

def outwardEdge (ij : Fin 40 × Fin 3) : ℤ :=
  let v := faceData ij
  orient (tri ij.1) * edge v.1 v.2.1 v.2.2

def word (p : Node) := [p.x,p.y,p.u,p.v,p.body]

theorem word_inj (a b : Node) : word a = word b ↔ a = b := by
  cases a
  cases b
  simp [word]

def code (ij : Fin 40 × Fin 3) :=
  let v := faceData ij
  (word v.1,word v.2.1,word v.2.2)

def matchesSide (e : Fin 45) : Bool :=
  match minus e with
  | none => true
  | some ij =>
    let v := code (plus e)
    decide ((code ij = v ∨ code ij = (v.2.2,v.2.1,v.1)) ∧
      outwardEdge (plus e) + outwardEdge ij = 0)

theorem check_internal : every matchesSide = true := by decide +kernel

theorem internal (e : Fin 45) (ij : Fin 40 × Fin 3) (h : minus e = some ij) :
    let v := faceData (plus e)
    (faceData ij = v ∨ faceData ij = (v.2.2,v.2.1,v.1)) ∧
      outwardEdge (plus e) + outwardEdge ij = 0 := by
  have u := (every_eq _).mp check_internal e
  simp only [matchesSide,h,decide_eq_true_eq,code,Prod.mk.injEq,word_inj] at u
  simpa only [Prod.ext_iff] using u

def occupied :=
  (List.finRange 45).map plus ++ (List.finRange 45).filterMap minus

theorem unique_slots : occupied.Nodup := by decide +kernel

theorem stationary :
    ∀ i : Fin 40, ∀ j k : Fin 3,
      let a := node (tri i) j k
      a.body = 0 ∨ (a.body = 1 ∧ a.u = 0 ∧ a.v = 0) := by decide +kernel
end Kasumi.CaseForce.Patch.Snapshot
#print axioms Kasumi.CaseForce.Patch.Snapshot.word_inj
#print axioms Kasumi.CaseForce.Patch.Snapshot.check_internal
#print axioms Kasumi.CaseForce.Patch.Snapshot.internal
#print axioms Kasumi.CaseForce.Patch.Snapshot.unique_slots
#print axioms Kasumi.CaseForce.Patch.Snapshot.stationary
