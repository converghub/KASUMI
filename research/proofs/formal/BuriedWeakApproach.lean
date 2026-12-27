import BuriedWeakNormal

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

def eventState (e : Event) := stateAt P T ξ e.1.1 e.1.2 e.2.2
def lifted (w : Buried.Field) (e : Event) :=
  value P.D P.b e.2.2 w e.1.1 (offset P c e)

def Presents (σ : ℝ) (w : Buried.Field) :=
  ∀ᶠ e in approach P (site ξ k.val) r d t u σ, eventState P T ξ e = lifted P (site ξ k.val) w e

def HasTraces (W₁ W₂ : Buried.Field) :=
  Presents P T ξ k r d t u (-1) W₁ ∧ Presents P T ξ k r d t u 1 W₂

theorem local_branch (e : Event) (hr : r^2=1)
    (hs : 0 < radialAt P (site ξ k.val) r e)
    (he : radialAt P (site ξ k.val) r e < 2) :
    eventState P T ξ e = lifted P (site ξ k.val)
      (active P (ok T k) r e.1.1 (radialAt P (site ξ k.val) r e)) e := by
  unfold radialAt offset at hs he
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

theorem present_branch (hr : r^2=1) {σ : ℝ} (lo : (fixed 0).pos t < d.pos t)
    (hi : d.pos t < (fixed 2).pos t)
    (h : ∀ᶠ e in approach P (site ξ k.val) r d t u σ,
      active P (ok T k) r e.1.1 (radialAt P (site ξ k.val) r e) = w) :
    Presents P T ξ k r d t u σ w := by
  unfold Presents
  filter_upwards [above_wall P hr lo σ,below_wall P hr hi σ,h] with e hs he ha
  rw [local_branch P T ξ k r e hr hs he,ha]

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.local_branch
#print axioms Kasumi.BuriedWeak.present_branch
