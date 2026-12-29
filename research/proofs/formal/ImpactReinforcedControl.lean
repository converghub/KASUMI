import ImpactReinforcedHeat
import ImpactAtlasControl

/-! The same observation on any finite list of moving walls, with
the original tie rule at coincident sheets. Identical eight-component
allocations use the same discrete histories on both sides. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Control

variable {I : Type} {S : Material} {p : Flow.Mesh I} {J J' : Flow.Loads I}
    {C C' : Flow.State I → Current}

theorem wall_eq (hp : Every (Fits S) p) (hc : ∀ m, Fits S m → C' (state S m) = C m)
    (w : Wall) (ws : List Wall) :
    Control.inside w ws (mesh S p) C' = Control.inside w ws p C := by
  have ht : actual C' w.g w.s (mesh S p) = actual C w.g w.s p := by
    funext y
    delta actual normal
    rw [near_mesh,hc _ (every_near hp _ _ _)]
  rw [Control.inside,Control.inside,ht]

theorem net_eq (hp : Every (Fits S) p) (hc : ∀ m, Fits S m → C' (state S m) = C m)
    (ws : List Wall) : net (mesh S p) C' ws = net p C ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    funext φ
    simp only [net,ih,Control.outgoing,wall_eq hp hc]

theorem slice_eq (hp : Every (Fits S) p) (hc : ∀ m, Fits S m → C' (state S m) = C m)
    (ws : List Wall) (w : Wall) :
    slice (mesh S p) C' ws w = slice p C ws w := by
  have he : (fun y => C' (near w.g w.s (mesh S p) y) 0 (face w.g y)) =
      (fun y => C (near w.g w.s p y) 0 (face w.g y)) := by
    funext y
    rw [near_mesh,hc _ (every_near hp _ _ _)]
  simp only [slice,he]

theorem phase_net (hp : Every (Fits S) p) (ws : List Wall) (i : I) (q : Flow.Qty) :
    net (mesh S p) (Flow.flux i q) ws = net p (Flow.flux i q) ws :=
  net_eq hp (fun _ hm => flux_eq hm i q) ws

variable [Fintype I]

theorem ledger_eq (hp : Every (Fits S) p) (hj : Preserves S J J')
    (ws : List Wall) (a b : ℝ) :
    ledger (mesh S p) J' ws a b = ledger p J ws a b := by
  have hc (m : Flow.State I) (_ : Fits S m) : current (state S m) = current m := rfl
  simp only [ledger,Control.exterior,net_eq hp hc,slice_eq hp hc,work hp hj,heats hp hj]

open CompareFV

theorem allocation_eq {C F P A : Type*} [Fintype C] [Fintype F] [Fintype P] [Fintype A]
    (hp : Every (Fits S) p) (hj : Preserves S J J') (ws : List Wall)
    (M : Scheme C F P A) (q : ℝ → FaceHeat.State C P A) (t : ℕ → ℝ)
    (v z : ℕ → FaceHeat.State C P A) (N : ℕ) (a b : ℝ) :
    Balance.allocation M q t v z N a b (ledger (mesh S p) J' ws a b) =
      Balance.allocation M q t v z N a b (ledger p J ws a b) := by
  rw [ledger_eq hp hj]

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.wall_eq
#print axioms Kasumi.Impact.Atlas.Reinforced.net_eq
#print axioms Kasumi.Impact.Atlas.Reinforced.slice_eq
#print axioms Kasumi.Impact.Atlas.Reinforced.phase_net
#print axioms Kasumi.Impact.Atlas.Reinforced.ledger_eq
#print axioms Kasumi.Impact.Atlas.Reinforced.allocation_eq
