import InteractionLimit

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

open Filter Topology
variable (P : FlowData) (T : Buried.Train a) (ξ : ℝ) (k : Index T)
    (c r : ℝ) (d : Wall) (t : ℝ) (u : Cross)

def StatesAt (σ : ℝ) (w : Fan.Field) :=
  LimitOn P T ξ k r d t u σ (value P.D P.B u.2 w t (r*d.pos t))

def TracedShock :=
  let p := T.points.get k
  let q₁ := before (t:=t) (ok T k) P.D P.B u.2 P.α r
  let q₂ := after (t:=t) (ok T k) P.D P.B u.2 P.α r
  LimitOn P T ξ k r (BuriedWeak.shock a p) t u 1 q₁ ∧
  LimitOn P T ξ k r (BuriedWeak.shock a p) t u (-1) q₂ ∧
  Through (g P.L P.hL) (inward r) (wave P.D r p) p t q₁ q₂

def TracedContact (W₁ W₂ : Fan.Field) :=
  StatesAt P T ξ k r d t u (-1) W₁ ∧ StatesAt P T ξ k r d t u 1 W₂ ∧
    Material (g P.L P.hL) (P.D-r)
      (value P.D P.B u.2 W₁ t (r*d.pos t)) (value P.D P.B u.2 W₂ t (r*d.pos t))

def Interfaces :=
  TracedShock P T ξ k r t u ∧
  TracedContact P T ξ k r (contact a (T.points.get k)) t u
    (fore (ok T k) P.α r) (mid a (T.points.get k) P.α r) ∧
  TracedContact P T ξ k r movingEdge t u (mid a (T.points.get k) P.α r) (outerLayer r)

variable (hr : r^2=1) (ht : t ∈ times a)
include hr ht

theorem physical_shock : TracedShock P T ξ k r t u := by
  have h := shock_sides P T ξ k r t u hr ht
  have l := state_limit P T ξ k r _ t u hr (σ:=1) (by norm_num) (fore_cont ..) h.2
  have q := state_limit P T ξ k r _ t u hr (σ:= -1) (by norm_num) (rear_cont ..) h.1
  simp only [BuriedWeak.shock,fore_same _ _ _ _ _ _ ht] at l
  simp only [BuriedWeak.shock,rear_same _ _ _ _ _ _ (core_sign (ok T k) ht r hr) ht] at q
  exact ⟨l,q,through (ok T k) P.D P.B u.2 P.α r hr P.L P.hL t⟩

theorem physical_interfaces : Interfaces P T ξ k r t u := by
  have h := first_sides P T ξ k r t u hr ht
  have h' := second_sides P T ξ k r t u hr ht
  refine ⟨physical_shock P T ξ k r t u hr ht,
    ⟨state_limit P T ξ k r _ t u hr (by norm_num) (fore_cont ..) h.1,
      state_limit P T ξ k r _ t u hr (by norm_num) (mid_cont ..) h.2,?_⟩,
    ⟨state_limit P T ξ k r _ t u hr (by norm_num) (mid_cont ..) h'.1,
      state_limit P T ξ k r _ t u hr (by norm_num) (far_cont ..) h'.2,?_⟩⟩
  · rw [fore_same _ _ _ _ _ _ ht,mid_same _ _ _ _ _ ht]
    exact inner_contact ..
  rw [mid_same _ _ _ _ _ ht]
  exact outer_contact ht ..

end Kasumi.Interaction
#print axioms Kasumi.Interaction.physical_shock
#print axioms Kasumi.Interaction.physical_interfaces
