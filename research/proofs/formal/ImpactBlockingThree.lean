import ImpactBlockingLocal

/-! Sharpness at a compressive jump. The two shock readings are free to keep.
Even then, each of three additional sites is essential to reject P > 10.
All input numbers below use denominator two. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Three
open Quadratic Set Receipt

def left : Receipt.Row := ⟨60,0,-153,2,18⟩
def right : Receipt.Row := ⟨20,6,67,20,24⟩
def data : List Receipt.Row :=
  [left,right,⟨28,-4,-105,16,18⟩,⟨28,4,-25,16,22⟩,⟨14,0,61,22,20⟩]
def A := table 2 data
def l : Fin 5 := 0
def r : Fin 5 := 1

def reject : Surd.Obstruction 5 :=
  ⟨.inl (2,4),.inl (3,4),.inr false,1,1,8⟩

def pick (k : Fin 3) : Fin 4 → Fin 5 :=
  ![0,1,![3,2,2] k,![4,4,3] k]

def reduced (k : Fin 3) :=
  [left,right,data.get (pick k 2),data.get (pick k 3)]

def trial : Fin 3 → Trial :=
  ![⟨100,-5,1001,1010⟩,⟨100,-5,1001,990⟩,⟨100,10,1001,1000⟩]

theorem audited : CappedCheck.check 2 2 data = true := by decide +kernel

theorem hidden : CappedCheck.hidden data l r = true := by decide +kernel

theorem compresses : Compressive A l r :=
  compressive (d := 2) (rows := data) (l := l) (r := r) (by decide +kernel)

theorem rejected : NoChart 2 2 20 0 data l r :=
  Surd.rejects (D := 2) (t := 2) (p := 20) (q := 0) (w := reject)
    (data := data) (l := l) (r := r) (by decide +kernel) hidden

theorem reduced_check : ∀ k, CappedCheck.check 2 2 (reduced k) = true ∧
    CappedCheck.hidden (reduced k) (0 : Fin 4) (1 : Fin 4) = true ∧
    accepts 2 2 20 0 (reduced k) (0 : Fin 4) (1 : Fin 4) (trial k) = true := by decide +kernel

theorem picked (k : Fin 3) : table 2 (reduced k) = A ∘ pick k := by
  funext i
  fin_cases i <;> rfl

theorem each_deletion (k : Fin 3) :
    ∃ F, screened (value 2 2) (target A l r) (value 2 20) (value 2 0) F ∧
      Reads (A ∘ pick k) F := by
  obtain ⟨hc,hu,ht⟩ := reduced_check k
  obtain ⟨F,hF,hr⟩ := (admission hc hu (p := 20) (q := 0) (by decide) (by decide)).mp ⟨_,ht⟩
  rw [picked k] at hr
  exact ⟨F,hF,hr⟩

theorem pair_covered : ∀ i j : Fin 5, ∃ k, (∃ a, pick k a = i) ∧
    (∃ b, pick k b = j) := by decide +kernel

theorem shock_kept : ∀ k, pick k 0 = l ∧ pick k 1 = r := by decide +kernel

theorem any_two (i j : Fin 5) :
    ∃ F, screened (value 2 2) (target A l r) (value 2 20) (value 2 0) F ∧
      Reads (A ∘ ![l,r,i,j]) F := by
  obtain ⟨k,⟨a,rfl⟩,b,rfl⟩ := pair_covered i j
  obtain ⟨F,hF,hr⟩ := each_deletion k
  refine ⟨F,hF,?_⟩
  have he : (![l,r,pick k a,pick k b] : Fin 4 → Fin 5) =
      pick k ∘ ![0,1,a,b] := by
    funext z
    fin_cases z
    · exact (shock_kept k).1.symm
    · exact (shock_kept k).2.symm
    · rfl
    rfl
  rw [he]
  exact subreads ![0,1,a,b] hr

theorem necessary : ¬ Small 2 2 2 20 0 data l r := by
  apply lower_bound hidden
  intro f
  obtain ⟨F,hF,hr⟩ := any_two (f 0) (f 1)
  refine ⟨F,hF,?_⟩
  intro i
  fin_cases i
  · exact hr 2
  exact hr 3

theorem sharp :
    Compressive A l r ∧ Small 3 2 2 20 0 data l r ∧ ¬ Small 2 2 2 20 0 data l r :=
  ⟨compresses,(sparse_three audited hidden (by decide) (by decide)).mpr rejected,necessary⟩

end Kasumi.Impact.Envelope.Blocking.Three
#print axioms Kasumi.Impact.Envelope.Blocking.Three.audited
#print axioms Kasumi.Impact.Envelope.Blocking.Three.hidden
#print axioms Kasumi.Impact.Envelope.Blocking.Three.compresses
#print axioms Kasumi.Impact.Envelope.Blocking.Three.rejected
#print axioms Kasumi.Impact.Envelope.Blocking.Three.reduced_check
#print axioms Kasumi.Impact.Envelope.Blocking.Three.picked
#print axioms Kasumi.Impact.Envelope.Blocking.Three.each_deletion
#print axioms Kasumi.Impact.Envelope.Blocking.Three.pair_covered
#print axioms Kasumi.Impact.Envelope.Blocking.Three.shock_kept
#print axioms Kasumi.Impact.Envelope.Blocking.Three.any_two
#print axioms Kasumi.Impact.Envelope.Blocking.Three.necessary
#print axioms Kasumi.Impact.Envelope.Blocking.Three.sharp
