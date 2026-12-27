import BuriedWeakLimit
import BuriedTwist

/-! At every listed sheet, the actual limits of the Eulerian field satisfy the corresponding compressive or material condition with its laboratory speed. -/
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

open Filter Topology
variable (P : Setup) (T : Train a) (ξ : ℝ) (k : Index T)
    (c r : ℝ) (d : Wall) (t : ℝ) (u : Cross)

def StatesAt (σ : ℝ) (w : Buried.Field) :=
  LimitOn P T ξ k r d t u σ (value P.D P.b u.2 w t (r*d.pos t))

def TracedShock :=
  let p := T.points.get k
  let q₁ := before (t:=t) (ok T k) P.D P.b u.2 P.α r
  let q₂ := after (t:=t) (ok T k) P.D P.b u.2 P.α r
  LimitOn P T ξ k r (shock a p) t u 1 q₁ ∧
  LimitOn P T ξ k r (shock a p) t u (-1) q₂ ∧
  Through (g P.L P.hL) (inward r) (wave P.D r p) p q₁ q₂

def TracedContact (W₁ W₂ : Buried.Field) :=
  StatesAt P T ξ k r d t u (-1) W₁ ∧ StatesAt P T ξ k r d t u 1 W₂ ∧
    Material (g P.L P.hL) (P.D-r)
      (value P.D P.b u.2 W₁ t (r*d.pos t)) (value P.D P.b u.2 W₂ t (r*d.pos t))

def Interfaces :=
  TracedShock P T ξ k r t u ∧
  TracedContact P T ξ k r (contact a (T.points.get k)) t u
    (inlet (ok T k) P.α r) (buffer a P.α r) ∧
  TracedContact P T ξ k r movingEdge t u (buffer a P.α r) (ambient r)

variable (hc : Continuous P.b) (hr : r^2=1) (ht : t ∈ times a)
include hc hr ht

theorem physical_shock : TracedShock P T ξ k r t u := by
  have h := shock_sides P T ξ k r t u hr ht
  exact ⟨state_limit P T ξ k r _ t u hc hr (by norm_num) (global_inlet ..) h.2,
    state_limit P T ξ k r _ t u hc hr (by norm_num) (global_middle ..) h.1,
    through (ok T k) P.D P.b u.2 P.α r hr P.L P.hL t⟩

theorem physical_interfaces : Interfaces P T ξ k r t u := by
  have h := first_sides P T ξ k r t u hr ht
  have h' := second_sides P T ξ k r t u hr ht
  exact ⟨physical_shock P T ξ k r t u hc hr ht,
    ⟨state_limit P T ξ k r _ t u hc hr (by norm_num) (global_inlet ..) h.1,
      state_limit P T ξ k r _ t u hc hr (by norm_num) (global_buffer ..) h.2,
      inner_contact ..⟩,
    ⟨state_limit P T ξ k r _ t u hc hr (by norm_num) (global_buffer ..) h'.1,
      state_limit P T ξ k r _ t u hc hr (by norm_num) (global_ambient ..) h'.2,
      outer_contact ht ..⟩⟩

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.physical_shock
#print axioms Kasumi.BuriedWeak.physical_interfaces
