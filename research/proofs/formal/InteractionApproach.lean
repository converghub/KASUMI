import InteractionBoundary
import BuriedWeakNormal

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

/-! The auxiliary setup supplies only the translation speed to the
    existing definition of a one-sided filter in four variables. -/
def geometry (P : FlowData) : BuriedWeak.Setup := ⟨P.D,fun _ => P.B,P.α,P.L,P.hL⟩

open Filter Topology
variable (P : FlowData) (T : Buried.Train a) (ξ : ℝ) (k : Index T)
    (c r : ℝ) (d : Wall) (t : ℝ) (u : Cross)

def eventState (e : Event) := stateAt P T ξ e.1.1 e.1.2 e.2.2
def lifted (w : Fan.Field) (e : Event) :=
  value P.D P.B e.2.2 w e.1.1 (offset (geometry P) c e)

def Presents (σ : ℝ) (w : Fan.Field) :=
  ∀ᶠ e in approach (geometry P) (site ξ k.val) r d t u σ, eventState P T ξ e = lifted P (site ξ k.val) w e

def HasTraces (W₁ W₂ : Fan.Field) :=
  Presents P T ξ k r d t u (-1) W₁ ∧ Presents P T ξ k r d t u 1 W₂

theorem local_branch (e : Event) (hr : r^2=1)
    (hs : 0 < radialAt (geometry P) (site ξ k.val) r e)
    (he : radialAt (geometry P) (site ξ k.val) r e < 2) :
    eventState P T ξ e = lifted P (site ξ k.val)
      (active P (ok T k) r e.1.1 (radialAt (geometry P) (site ξ k.val) r e)) e := by
  unfold radialAt offset geometry at hs he
  have hin : e.1.2 ∈ Ioc (site ξ k.val+P.D*e.1.1-2) (site ξ k.val+P.D*e.1.1+2) := by
    rcases sq_eq_one_iff.mp hr with hr'|hr' <;>
      rw [hr'] at hs he <;> constructor <;> linarith
  unfold eventState stateAt
  rw [sampleAt P T ξ k e.1.1 e.1.2 hin]
  unfold cellAt
  rcases sq_eq_one_iff.mp hr with hr'|hr' <;> subst r
  · rw [if_neg (show ¬e.1.2 ≤ site ξ k.val+P.D*e.1.1 by linarith)]
    rfl
  rw [if_pos (show e.1.2 ≤ site ξ k.val+P.D*e.1.1 by linarith)]
  rfl

theorem present_branch (hr : r^2=1) {σ : ℝ} (lo : (BuriedWeak.fixed 0).pos t < d.pos t)
    (hi : d.pos t < (BuriedWeak.fixed 2).pos t)
    (h : ∀ᶠ e in approach (geometry P) (site ξ k.val) r d t u σ,
      active P (ok T k) r e.1.1 (radialAt (geometry P) (site ξ k.val) r e) = w) :
    Presents P T ξ k r d t u σ w := by
  unfold Presents
  filter_upwards [above_wall (geometry P) hr lo σ,below_wall (geometry P) hr hi σ,h] with e hs he ha
  rw [local_branch P T ξ k r e hr hs he,ha]

variable (hr : r^2=1) (ht : t ∈ times a)
include hr ht
theorem shock_sides :
    HasTraces P T ξ k r (BuriedWeak.shock a (T.points.get k)) t u (rear (ok T k) P.α r)
      (fore (ok T k) P.α r) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ordered (ok T k) ht
  have he := (h₂.trans h₃).trans h₄
  constructor
  · apply present_branch P T ξ k r _ t u hr h₁ he
    filter_upwards [smaller_side (geometry P),below_wall (geometry P) hr h₂ (-1),
      below_wall (geometry P) hr (h₂.trans h₃) (-1)] with e hc hm ho
    simp only [movingEdge,contact,BuriedWeak.shock] at hc hm ho
    rw [active,if_pos ho.le,if_pos hm.le,if_pos hc.le]
  apply present_branch P T ξ k r _ t u hr h₁ he
  filter_upwards [larger_side (geometry P),below_wall (geometry P) hr h₂ 1,
    below_wall (geometry P) hr (h₂.trans h₃) 1] with e hc hm ho
  simp only [movingEdge,contact,BuriedWeak.shock] at hc hm ho
  rw [active,if_pos ho.le,if_pos hm.le,if_neg (not_le.mpr hc)]

theorem first_sides :
    HasTraces P T ξ k r (contact a (T.points.get k)) t u (fore (ok T k) P.α r)
      (mid a (T.points.get k) P.α r) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ordered (ok T k) ht
  constructor
  · apply present_branch P T ξ k r _ t u hr (h₁.trans h₂) (h₃.trans h₄)
    filter_upwards [smaller_side (geometry P),above_wall (geometry P) hr h₂ (-1),
      below_wall (geometry P) hr h₃ (-1)] with e hm hc ho
    simp only [movingEdge,contact,BuriedWeak.shock] at hm hc ho
    rw [active,if_pos ho.le,if_pos hm.le,if_neg (not_le.mpr hc)]
  apply present_branch P T ξ k r _ t u hr (h₁.trans h₂) (h₃.trans h₄)
  filter_upwards [larger_side (geometry P),below_wall (geometry P) hr h₃ 1] with e hm ho
  simp only [movingEdge,contact,BuriedWeak.shock] at hm ho
  rw [active,if_pos ho.le,if_neg (not_le.mpr hm)]

theorem second_sides :
    HasTraces P T ξ k r movingEdge t u (mid a (T.points.get k) P.α r) (outerLayer r) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ordered (ok T k) ht
  constructor
  · apply present_branch P T ξ k r _ t u hr ((h₁.trans h₂).trans h₃) h₄
    filter_upwards [smaller_side (geometry P),above_wall (geometry P) hr h₃ (-1)] with e ho hm
    simp only [movingEdge,contact,BuriedWeak.shock] at ho hm
    rw [active,if_pos ho.le,if_neg (not_le.mpr hm)]
  apply present_branch P T ξ k r _ t u hr ((h₁.trans h₂).trans h₃) h₄
  filter_upwards [larger_side (geometry P)] with e ho
  simp only [movingEdge,contact,BuriedWeak.shock] at ho
  rw [active,if_neg (not_le.mpr ho)]

end Kasumi.Interaction
#print axioms Kasumi.Interaction.local_branch
#print axioms Kasumi.Interaction.present_branch
#print axioms Kasumi.Interaction.shock_sides
#print axioms Kasumi.Interaction.first_sides
#print axioms Kasumi.Interaction.second_sides
