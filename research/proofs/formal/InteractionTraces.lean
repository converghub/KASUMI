import InteractionRegions
import BuriedWeakTraces

/-! Contact traces and shock sheet densities. A pressure offset does not
    acquire the factor corresponding to transverse expansion. -/
noncomputable section
namespace Kasumi.Interaction
open Set
open Fan
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
open BuriedWeak
attribute [local simp] SlipShock.final_coord

open Buried (inward wave Material Train)
open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable {a : Range} {p t x : ℝ} {w : Fan.Field}

def irreversible (i : I) (p t : ℝ) := j i*rate p*thin t/2
def reversible (L : I → ℝ) (i : I) (p t : ℝ) :=
  j i*(p+1)*thin t/2-L i-irreversible i p t
def generated (i : I) (p t : ℝ) := j i*(p-1)*thin t*Jump.entropy 2 p
def atom (L : I → ℝ) (i : I) (p t : ℝ) : Kind → ℝ
  | .mass | .momentum _ | .energy => 0
  | .internal => reversible L i p t+irreversible i p t
  | .entropy => generated i p t

theorem no_atom {m : Kind} (hc : conservative m) (L : I → ℝ) (i : I) (p t : ℝ) :
    atom L i p t m = 0 := by
  cases m <;> simp_all only [conservative,atom]

variable (h : Admits a p) (D B z α r : ℝ) (hr : r^2 = 1) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
  (i : I) (ht : t ∈ times a)

theorem rear_same (hx : 0 ≤ r*x) (ht : t ∈ times a) :
    value D B z (rear h α r) t x = value D B z (middle h α r) t x := by
  simp only [rear,middle,value,lift,density,pressure,(wake_same h ht hx).1]

theorem rear_derivatives (hx : 0 ≤ r*x) (ht : t ∈ times a) :
    (rear h α r).ax t x=(middle h α r).ax t x ∧
    (rear h α r).da t x=(middle h α r).da t x := by
  simp only [rear,middle,lift,(wake_same h ht hx).1,(wake_same h ht hx).2,and_self]

theorem fore_same (ht : t ∈ times a) :
    value D B z (fore h α r) t x = value D B z (inlet h α r) t x := by
  simp only [fore,inlet,frozen,still,value,lift,density,pressure,calm_same _ _ _ ht.1]

theorem mid_same (ht : t ∈ times a) :
    value D B z (mid a p α r) t x = value D B z (buffer a p α r) t x := by
  simp only [mid,buffer,frozen,still,value,lift,density,pressure,calm_same _ _ _ ht.1]

theorem qratio :
    (after (t:=t) h D B z α r i).p/(before (t:=t) h D B z α r i).p=p := by
  change (j i*(p*thin t))/(j i*(1*thin t))=p
  have hj := SlipShock.j_pos i
  have hh := thin_pos t
  field_simp
  ring

include hr
theorem jump_entropy :
    FrontHeat.entropyFlux (g L hL i) (inward r) (wave D r p) (after (t:=t) h D B z α r i) -
    FrontHeat.entropyFlux (g L hL i) (inward r) (wave D r p) (before (t:=t) h D B z α r i) =
      generated i p t := by
  have hh := through h D B z α r hr L hL t
  have hm : 0 < NormalTrace.j (inward r) (wave D r p) (before (t:=t) h D B z α r i) := by
    rw [hh.mass]
    exact mul_pos (mul_pos (SlipShock.j_pos i) (sub_pos.mpr (strong h))) (thin_pos t)
  have he := FrontHeat.compress (hh.front i).2.1 (hh.front i).1 (hh.pressure i) hm
  rw [he.2.2.2.2.2.1,qratio,hh.mass]
  simp [g,generated]

theorem jump_at (m : Kind) :
    stream (normalIn D r p) (g L hL i) (after (t:=t) h D B z α r i) m -
    stream (normalIn D r p) (g L hL i) (before (t:=t) h D B z α r i) m =
      atom L i p t m := by
  have hh := through h D B z α r hr L hL t
  cases m with
  | internal =>
    have he := (FrontHeat.splitBoth (.inl (hh.front i))).1
    rw [hh.heat,hh.work] at he
    exact he
  | entropy => exact jump_entropy h D B z α r hr L hL i
  | _ =>
    rw [no_atom (by trivial)]
    exact sub_eq_zero.mpr (rh_transfer (by trivial) (hh.front i).1).symm

end Kasumi.Interaction
#print axioms Kasumi.Interaction.no_atom
#print axioms Kasumi.Interaction.rear_same
#print axioms Kasumi.Interaction.rear_derivatives
#print axioms Kasumi.Interaction.fore_same
#print axioms Kasumi.Interaction.mid_same
#print axioms Kasumi.Interaction.qratio
#print axioms Kasumi.Interaction.jump_entropy
#print axioms Kasumi.Interaction.jump_at
