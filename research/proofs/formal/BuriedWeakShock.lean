import BuriedWeakRegion

/-! A genuine compressive face has no source in conserved variables. Its entropy production and the reversible and irreversible parts of internal energy are kept separate. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)

def normalIn (D r p : ℝ) : Axis V := ⟨inward r,wave D r p⟩

def irreversible (i : I) (p : ℝ) := j i*rate p/2
def reversible (L : I → ℝ) (i : I) (p : ℝ) := j i*(p+1)/2-L i-irreversible i p
def generated (i : I) (p : ℝ) := j i*(p-1)*Jump.entropy 2 p
def atom (L : I → ℝ) (i : I) (p : ℝ) : Kind → ℝ
  | .mass | .momentum _ | .energy => 0
  | .internal => reversible L i p + irreversible i p
  | .entropy => generated i p

theorem no_atom {m : Kind} (hc : conservative m) (L : I → ℝ) (i : I) (p : ℝ) :
    atom L i p m = 0 := by
  cases m <;> simp_all only [conservative,atom]

theorem rh_transfer {m : Kind} (hc : conservative m) {e : EOS} {n : Axis V} {q q' : State V}
    (hr : FrontHeat.RH e n.ν n.D q q') :
    stream n e q m = stream n e q' m := by
  cases m with
  | mass => exact hr.mass
  | momentum k => exact hr.momentum k
  | energy => exact hr.energyFlux
  | internal => exact False.elim hc
  | entropy => exact False.elim hc

theorem contact_transfer (m : Kind) {e : EOS} {n : Axis V} {q q' : State V}
    (hr : FrontHeat.RH e n.ν n.D q q') (hp : q.p=q'.p) :
    stream n e q m = stream n e q' m := by
  cases m with
  | internal => exact (FrontHeat.null hr hp).1.symm
  | entropy => exact (FrontHeat.null hr hp).2.2.2.symm
  | _ => exact rh_transfer (by trivial) hr

variable (h : Admits a p) (D : ℝ) (b : ℝ → ℝ) (z α r : ℝ) (hr : r^2=1)
    (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I)

theorem qratio :
    (after (t:=t) h D b z α r i).p/(before (t:=t) h D b z α r i).p=p := by
  change (j i*p)/(j i*1)=p
  rw [mul_one,mul_div_cancel_left₀ _ (SlipShock.j_pos i).ne']

include hr
theorem jump_entropy :
    FrontHeat.entropyFlux (g L hL i) (inward r) (wave D r p) (after (t:=t) h D b z α r i) -
    FrontHeat.entropyFlux (g L hL i) (inward r) (wave D r p) (before (t:=t) h D b z α r i) =
      generated i p := by
  have hh := through h D b z α r hr L hL t
  have hm : 0 < NormalTrace.j (inward r) (wave D r p) (before (t:=t) h D b z α r i) := by
    rw [hh.mass]
    exact mul_pos (SlipShock.j_pos i) (sub_pos.mpr (strong h))
  have he := FrontHeat.compress (hh.front i).2.1 (hh.front i).1 (hh.pressure i) hm
  rw [he.2.2.2.2.2.1,qratio,hh.mass]
  simp [g,generated]

theorem jump_at (m : Kind) :
    stream (normalIn D r p) (g L hL i) (after (t:=t) h D b z α r i) m -
    stream (normalIn D r p) (g L hL i) (before (t:=t) h D b z α r i) m =
      atom L i p m := by
  have hh := through h D b z α r hr L hL t
  cases m with
  | internal =>
    have he := (FrontHeat.splitBoth (.inl (hh.front i))).1
    rw [hh.heat,hh.work] at he
    exact he
  | entropy => exact jump_entropy h D b z α r hr L hL i
  | _ =>
    rw [no_atom (by trivial)]
    exact sub_eq_zero.mpr (rh_transfer (by trivial) (hh.front i).1).symm

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.no_atom
#print axioms Kasumi.BuriedWeak.rh_transfer
#print axioms Kasumi.BuriedWeak.contact_transfer
#print axioms Kasumi.BuriedWeak.qratio
#print axioms Kasumi.BuriedWeak.jump_entropy
#print axioms Kasumi.BuriedWeak.jump_at
