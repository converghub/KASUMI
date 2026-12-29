import ImpactStableAllocation
import ImpactEnvelopeJoint

/-! Sharp joint prices for heat, pressure work and a correlated three-error certificate. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Stability
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope

open PhaseAffine
open Crossing (Profile)
open Curved (shock)
variable {r : Rig} {hp : 0 < (r.material true).p}
variable (v : Reconstruction (r.material true) hp r.o.rise)
variable (f : Profile)

variable {φ : Scalar}

open Control Film

def observe (c : ℝ) (w : Fin 5 → ℝ) (m : Balance.Ledger) :=
  c*m.work + w 0*m.front + w 1*m.drag + w 2*m.fluid + w 3*m.solid + w 4*m.slip

theorem observe_swap (c : ℝ) (w : Fin 5 → ℝ) (m : Balance.Ledger) (x : ℝ) :
    observe c w (swap m x) = (w 0-c)*x + observe c w m := by
  simp only [observe,swap]
  ring

variable {a b : ℝ} {ws : List Wall} {R S : ℝ}

theorem observe_move (h : Sample r ws a b) (c : ℝ) (w : Fin 5 → ℝ) (q : ℝ) :
    observe c w (book r f ws a b q) = (w 0-c)*exposure r (Control.unit (slab a b ws))*q +
      observe c w (book r f ws a b 0) := by
  rw [move f h 0 q,observe_swap]
  ring

theorem weighted (h : Sample r ws a b) (c : ℝ) (w : Fin 5 → ℝ)
    (d estimate radius : ℝ) :
    (∀ l : Models r, |observe c w (book r f ws a b (heat l)) + d - estimate| ≤ radius) ↔
    |observe c w (book r f ws a b (cap r/2)) + d - estimate| +
      |w 0-c| * (width r (Control.unit (slab a b ws))/2) ≤ radius := by
  let e := exposure r (Control.unit (slab a b ws))
  have he : 0 < e := strictly_seen (sees h)
  let m := (w 0-c)*e
  let y := observe c w (book r f ws a b 0) + d - estimate
  have eq (q : ℝ) : observe c w (book r f ws a b q) + d - estimate = m*q+y := by
    rw [observe_move f h]
    dsimp [m,y,e]
    ring
  have hh := affine_spread (cap_pos r).le m y radius
  have ew : |m| * (cap r / 2) = |w 0-c| * (width r (Control.unit (slab a b ws))/2) := by
    rw [show |m| = |w 0-c| * e by rw [show m = (w 0-c)*e from rfl,abs_mul,abs_of_pos he]]
    unfold width e
    ring
  rw [spread,if_neg (cap_pos r).ne,zero_add,sub_zero,ew] at hh
  simp only [eq,←hh]
  constructor
  · intro H q hq
    obtain ⟨l,rfl⟩ := (exact_choice (positive_solid r) q).mpr hq
    exact H l
  exact fun H l => H _ (heat_mem l)

def price (c : ℝ) (w : Fin 5 → ℝ) (width R S α β γ : ℝ) :=
  |w 0-c| * (width/2) + Film.margin R S α β γ

/-- Exact for the Cartesian product of the caloric models and the signed
error enclosure. No surjectivity assertion about a fixed discrete scheme. -/
theorem risk (h : Sample r ws a b) (c : ℝ) (w : Fin 5 → ℝ)
    (D α β γ estimate radius : ℝ) (hr : 0 ≤ R) (hs : 0 ≤ S) :
    (∀ l : Models r, ∀ x y z, CoupledErrors D R S x y z →
      |observe c w (book r f ws a b (heat l)) + α*x + β*y + γ*z - estimate| ≤ radius) ↔
    |observe c w (book r f ws a b (cap r/2)) + α*D - estimate| +
      price c w (width r (Control.unit (slab a b ws))) R S α β γ ≤ radius := by
  simp only [signed_spread D R S α β γ _ estimate radius hr hs,←le_sub_iff_add_le]
  rw [weighted f h,price,le_sub_iff_add_le,le_sub_iff_add_le,add_assoc]

end Kasumi.Impact.Atlas.Rail.Stability
#print axioms Kasumi.Impact.Atlas.Rail.Stability.observe_swap
#print axioms Kasumi.Impact.Atlas.Rail.Stability.observe_move
#print axioms Kasumi.Impact.Atlas.Rail.Stability.weighted
#print axioms Kasumi.Impact.Atlas.Rail.Stability.risk
