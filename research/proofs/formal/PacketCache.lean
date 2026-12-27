import PacketRefine
import OpticTable

/-! Prepare walk coefficients once, then reuse the same table for every accepted and rejected pressure trial, including the witness. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z B s c t q r u v : ℝ} {f g : ℕ → ℝ}
variable {P : Fin m → Channel ℚ} {b l w d e : ℚ} {q₀ : ℝ}
variable {C : Fin m → Channel ℝ}
open PressureScan
variable {full : ℚ} {box : ℚ × ℚ}
variable (hn : 2≤N) (hb : (b:ℝ)=base a) (hd : (d:ℝ)=depthOf a)
    (h : Valid (liftAll P))
variable {z₀ r₀ : ℚ} {o : Ordering}

abbrev Table (m : ℕ) := Held (Fin m → Held (ℚ → ℚ))

def rapidly (N : ℕ) (C : Channel ℚ) : Held (ℚ → ℚ) :=
  if C.degree<N then ⟨fun _ => 0,0⟩
  else if C.shift=0 then
    let a := (coefficient N C.degree:ℚ)
    ⟨fun x => a*x^C.degree,1⟩
  else
    let A := Optic.aliases N C.degree
    let W := memo (C.degree+1) (fun j => (C.degree.choose j:ℚ)*C.shift^(C.degree-j)*(A.get j:ℚ))
    ⟨fun x => horner W.get x (C.degree+1) 0,C.degree+1⟩

def prepare (N : ℕ) (P : Fin m → Channel ℚ) : Table m :=
  cache (fun i => rapidly N (P i))

theorem same_table (hn : 0<N) (P : Fin m → Channel ℚ) : prepare N P=scans N P := by
  have he (c : Channel ℚ) : rapidly N c=plan N c := by
    simp only [rapidly,plan,Optic.aliases_eq hn]
    rfl
  simp only [prepare,scans,he]

def verifyWith (N : ℕ) (b d w r : ℚ) (P : Fin m → Channel ℚ) (T : Table m) (z : ℚ) : Option Ordering :=
  if w=0 then some (Ray.cmp 0 r)
  else if 0≤z ∧ z≤shrink N b d then
    let L := level N b w z
    let close := fun (_ : Unit) => accept N b P T z
    let inside := fun (_ : Unit) =>
      let X := expand N b z
      decide (z<shrink N b d ∧ ∀ i, N≤(P i).degree → (T.get i).get X<2*(P i).error)
    if L<r then if inside () then none else some .lt
    else if r<L then if close () then some .gt else none
    else if close () ∧ ¬inside () then some .eq else none
  else none

def usingTable (N : ℕ) (b d w r : ℚ) (P : Fin m → Channel ℚ) (T : Table m) (k : ℕ) :=
  let X := find (accept N b P T) (shrink N b d) k
  let good := fun z => (verifyWith N b d w r P T z).isSome
  [X.1,X.2,PressureExact.recover k X.1 X.2].find? good

theorem check_eq (hn : 0<N) (P : Fin m → Channel ℚ) (b d w r z : ℚ) :
    verifyWith N b d w r P (prepare N P) z=verify N b d w r P z := by
  rw [same_table hn]
  rfl

theorem using_eq (hn : 0<N) (P : Fin m → Channel ℚ) (b d w r : ℚ) (k : ℕ) :
    usingTable N b d w r P (prepare N P) k=round N b d w r P k := by
  rw [same_table hn]
  rfl

end Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.same_table
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.check_eq
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.using_eq
